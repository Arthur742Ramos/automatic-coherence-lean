# A Fixed-Filler Pentagon Comparison in Kan Complexes

## Abstract

Fix a Kan complex with a chosen filler for every horn. A previous
front-seed criterion for the semantic pentagon asks for a comparison between
a particular triangle, the inner-right front of a chosen tetrahedral
construction, and a reflexivity triangle. We prove that this specified
comparison exists for every four composable paths, using the original
choices of fillers throughout. We also construct a Kan complex where the
front and reflexivity triangles differ even when the four inputs are
identity paths. In that example every comparison tetrahedron is
nondegenerate, yet the horn obtained by omitting face 2 has another filler. The comparison
therefore removes a separate input from the earlier fixed-operation
semantic pentagon, not just a definitional equality.

## What the two selected theorems establish

- `selected_front_contracts`: for any chosen Kan complex and four
  composable one-simplices, the exact inner-right front admits a 3-cell to
  reflexivity, with the other boundary faces fixed by the path convention.
  It also gives the 3-cell between the two full pentagon composites using
  the original associators and whiskering. No uniqueness of fillers, extra
  front seed, or replacement of the input operations is required.
- `selected_front_nontrivial`: there is a chosen Kan complex and a vertex
  where, on the four identity paths, that front differs from the reflexivity
  triangle. Every 3-cell with the required comparison boundary lies outside
  all three degeneracy images. One such 3-cell and a different tetrahedron
  fill the same horn, with face 2 omitted. They do not fill the same complete
  boundary.

The front is not an arbitrary triangle: it is the face with index 0 of the
specific chosen 3-horn filler whose three prescribed facets arise from
the lowest-level composition and associator construction. The target is
the reflexivity 2-cell on the right-associated composite of the last
three paths. The 3-cell is the ordinary simplicial comparison with the two
other sides constrained to be reflexive. The statement does not assert a
filler for every prescribed complete boundary.

## Proof and example

The reusable step is an exact-face comparison of horn fillers: two
fillers of the same horn give a comparison of their missing faces whose
other faces are the required degeneracies. For the pentagon, the proof
constructs the second filler of a specific back horn, obtains the full
fixed-operation comparison, and transports it to the prescribed
inner-right front. It therefore supplies the front datum rather than
assuming it or replacing the operations by equivalent ones. Lean's proof
uses classical choice to select one existence witness; no claim of an
executable or canonical filler algorithm is made.

In the example, an n-simplex assigns a Boolean value to each ordered triple
of vertices, with repetitions allowed. Horn faces give consistent labels on
all triples they see. The filler extends that partial assignment, using
a marked value on unseen triples of a 3-horn and an unmarked value otherwise.
At the all-false vertex, the selected front is marked on the triple
`(0,1,2)`; the reflexivity triangle is everywhere false. The comparison
must therefore have one nonzero face and three everywhere-false faces. In
every degenerate tetrahedron, two adjacent faces equal its originating
triangle. At least one of those two would have to be everywhere false here,
forcing the whole degeneracy to be everywhere false, a contradiction.
The zero tetrahedron agrees on the three faces other than face 2, providing
the second horn filler.

## Relation to existing work and scope

[Recursive Completion in Higher λ-Models, §6 and §9.3(1)](https://arxiv.org/html/2604.12981v1)
uses additional front data and asks whether it follows from the Kan model.
The first theorem discharges the pentagon part of that requirement for
the exact selected operations. The second distinguishes that statement
from a definitional equality or a unique-filler argument. The result is
about a particular constructive boundary problem, not the general fact
that Kan complexes model infinity-groupoids. See [Nikolaus, Algebraic Models
for Higher Categories](https://arxiv.org/abs/1003.1342) for that broader
chosen-filler setting. The intended audience is researchers formalizing
simplicial homotopy or higher λ-semantics who need to keep their concrete
operations fixed.

The repository separately verifies the corrected admissible-map λ-model
interface and the bridge to the paper's exact continuous K∞ interpretation.
The β/η representatives in that bridge are distinct **points**, not
distinct parallel edges in the formalized constant carrier. Neither
selected theorem claims separation of reductions as edges, a nonzero
homotopy class, or coherence in every dimension. Those facts are not
needed for these selected statements.
