import type { Term } from "@rdfjs/types";
import { OWL_NS, RDF_NS, RDFS_NS, XSD_NS } from "@/owl2rl/vocabulary.ts";

const HUB_NAMESPACES = [RDF_NS, RDFS_NS, OWL_NS, XSD_NS];

/**
 * isHub is `true` for the vocabulary terms every graph shares. They are left
 * out when finding which triples a retraction can affect, because two triples
 * that only share `rdf:type` do not derive anything from each other.
 */
export function isHub(term: Term): boolean {
  return (
    term.termType === "NamedNode" &&
    HUB_NAMESPACES.some((namespace) => term.value.startsWith(namespace))
  );
}

/** INSTANCE_VOCABULARY are the vocabulary predicates that relate instances. */
const INSTANCE_VOCABULARY = new Set([
  `${RDF_NS}type`,
  `${OWL_NS}sameAs`,
  `${OWL_NS}differentFrom`,
  "http://www.w3.org/2000/01/rdf-schema#label",
  "http://www.w3.org/2000/01/rdf-schema#comment",
  "http://www.w3.org/2000/01/rdf-schema#seeAlso",
  "http://www.w3.org/2000/01/rdf-schema#isDefinedBy",
]);

/**
 * isInstance is `true` for a triple about individuals: an ordinary property
 * between two terms, `rdf:type` to a class that is not OWL or RDFS vocabulary,
 * `owl:sameAs`, `owl:differentFrom` and annotations. Everything else (the
 * ontology: subclass, domain and range, property characteristics, restrictions,
 * lists) is schema, and retracting it recomputes the whole closure, since a
 * class or property is shared by instances all over the graph.
 */
export function isInstance([, p, o]: readonly Term[]): boolean {
  if (p!.termType !== "NamedNode") return false;
  if (!isHub(p!)) return true;
  if (!INSTANCE_VOCABULARY.has(p!.value)) return false;
  return p!.value !== `${RDF_NS}type` || !isHub(o!);
}

/**
 * connectors are the terms of an instance triple that link it to other
 * instance triples: its subject and object. Its predicate and the class of an
 * `rdf:type` triple are schema terms that instances share without depending on
 * each other, so they do not connect.
 */
export function connectors(triple: readonly Term[]): Term[] {
  if (!isInstance(triple)) return [];
  const [s, p, o] = triple as [Term, Term, Term];
  const linked = p.value === `${RDF_NS}type` ? [s] : [s, o];
  return linked.filter((term) => !isHub(term));
}
