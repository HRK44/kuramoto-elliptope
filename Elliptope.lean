import Elliptope.EdgeClassification
import Elliptope.Threshold

/-!
# Kuramoto–Elliptope Theorem

* `Elliptope.kuramoto_elliptope` states Theorem 1 using one coordinate per
  undirected edge. The same statement is available as `Elliptope.theorem1_edges`.
* `Elliptope.theorem1` is the same classification using symmetric masked matrices.
* `Elliptope.noncut_iff` transfers existence on each individual dense graph.
* `Elliptope.corollary2` transfers the sharp threshold given the two circle inputs.
-/

#print axioms Elliptope.kuramoto_elliptope
#print axioms Elliptope.theorem1_edges
#print axioms Elliptope.theorem1
#print axioms Elliptope.noncut_iff
#print axioms Elliptope.existsUnique_octic
#print axioms Elliptope.constant_bounds
#print axioms Elliptope.corollary2
