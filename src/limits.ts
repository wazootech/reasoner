import type { Term } from "@rdfjs/types";
import { termSize, textWork } from "@/term-size.ts";

/**
 * ReasonerLimits bound what one reasoner may use. Leave one out for no limit.
 *
 * They are counted while the reasoner works, not timed, so they also hold where
 * the clock stands still during synchronous work. When a limit is reached, the
 * call throws {@link ReasonerLimitError}.
 */
export interface ReasonerLimits {
  /**
   * maxDerivedFacts is how many facts the reasoner may hold beyond the quads it
   * was given, and how many quads beyond those one call may list. Facts it keeps
   * only for its own use count too: the members of a list, the steps of a
   * property chain, the type of each literal. So do the 115 or so facts of the
   * OWL vocabulary itself.
   */
  readonly maxDerivedFacts?: number;
  /**
   * maxDerivedSize is how many characters of text the quads one call lists may
   * have beyond the quads the reasoner was given, counting a term each time it
   * is repeated. Terms that the rules make up count too.
   */
  readonly maxDerivedSize?: number;
  /**
   * maxWork is how many steps the reasoner may take in its lifetime, over every
   * call. A step is about one fact looked at while matching the rules, and most
   * take less than a microsecond.
   */
  readonly maxWork?: number;
}

/**
 * ReasonerLimitError says that a limit in {@link ReasonerLimits} was reached.
 * The reasoner can't be used after it: every later call throws this error again,
 * so a closure that is only partly computed is never read. Make a new one.
 */
export class ReasonerLimitError extends Error {
  override readonly name = "ReasonerLimitError";
  constructor(
    /** limit is the option that was reached. */
    readonly limit: keyof ReasonerLimits,
    /** maximum is the value of that option. */
    readonly maximum: number,
  ) {
    super(
      `Reasoning needs more than ${limit} allows (${maximum}). This reasoner can't be used any more.`,
    );
  }
}

/** Holding counts what one engine holds. */
export interface Holding {
  /** store counts a derived fact. */
  store(): void;
  /** retire takes back `facts` that the engine dropped. */
  retire(facts: number): void;
  /** mint counts the text of a term that a rule made up. */
  mint(term: Term): void;
  /** release takes everything back, when the engine is dropped. */
  release(): void;
}

/** Meter counts what one reasoner uses, and throws when it reaches a limit. */
export class Meter {
  readonly #limits: Required<ReasonerLimits>;
  #error: Error | undefined;
  #facts = 0;
  #minted = 0;
  #work = 0;
  #givenFacts = 0;
  #givenSize = 0;

  constructor(limits: ReasonerLimits = {}) {
    const read = (name: keyof ReasonerLimits): number => {
      const value = limits[name] ?? Infinity;
      // NaN would never be reached, which is no limit at all.
      if (!(value >= 0)) throw new RangeError(`Invalid ${name}: ${value}`);
      return value;
    };
    this.#limits = {
      maxDerivedFacts: read("maxDerivedFacts"),
      maxDerivedSize: read("maxDerivedSize"),
      maxWork: read("maxWork"),
    };
  }

  /** check throws if a limit was reached before. */
  check(): void {
    if (this.#error !== undefined) throw this.#error;
  }

  /** fail makes every later {@link Meter.check} throw `error`, and throws it. */
  fail(error: Error): never {
    this.#error = error;
    throw error;
  }

  /** used is the work counted so far. */
  get used(): number {
    return this.#work;
  }

  /** work counts `steps` of reasoning. */
  work(steps: number): void {
    this.#work += steps;
    if (this.#work > this.#limits.maxWork) this.#exceed("maxWork");
  }

  /** hold starts counting what one engine holds. */
  hold(): Holding {
    let facts = 0;
    let minted = 0;
    return {
      store: () => {
        facts++;
        if (++this.#facts > this.#limits.maxDerivedFacts) {
          this.#exceed("maxDerivedFacts");
        }
      },
      retire: (retired) => {
        facts -= retired;
        this.#facts -= retired;
      },
      mint: (term) => {
        const size = termSize(term);
        minted += size;
        this.#minted += size;
        this.work(textWork(size));
        if (this.#minted > this.#limits.maxDerivedSize) {
          this.#exceed("maxDerivedSize");
        }
      },
      release: () => {
        this.#facts -= facts;
        this.#minted -= minted;
        facts = 0;
        minted = 0;
      },
    };
  }

  /** give counts a quad of the caller's, which the lists below may repeat. */
  give(size: number): void {
    this.#givenFacts++;
    this.#givenSize += size;
  }

  /** takeBack undoes one {@link Meter.give}. */
  takeBack(size: number): void {
    this.#givenFacts--;
    this.#givenSize -= size;
  }

  /**
   * list returns a function to call with the size of each quad before it is
   * added to one list, or yielded by one generator.
   */
  list(): (size: number) => void {
    const maxFacts = this.#limits.maxDerivedFacts + this.#givenFacts;
    const maxSize = this.#limits.maxDerivedSize + this.#givenSize;
    let facts = 0;
    let listed = 0;
    return (size) => {
      listed += size;
      this.work(1 + textWork(size));
      if (++facts > maxFacts) this.#exceed("maxDerivedFacts");
      if (listed > maxSize) this.#exceed("maxDerivedSize");
    };
  }

  #exceed(limit: keyof ReasonerLimits): never {
    this.fail(new ReasonerLimitError(limit, this.#limits[limit]));
  }
}
