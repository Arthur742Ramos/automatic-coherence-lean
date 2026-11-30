module

public import Mathlib
public import AutomaticCoherence.OrderedCylinderChainCoverage

@[expose] public section

open CategoryTheory Opposite Simplicial
namespace SSet.OrderedCylinderCertificate
universe u

def covers (n : Nat) (S : List Step) : Bool :=
  (chainWords n (fullCodes n)).all (present n S)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem certificate0_covers : covers 0 certificate0=true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem certificate1_covers : covers 1 certificate1=true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem certificate2_covers : covers 2 certificate2=true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem certificate3_covers : covers 3 certificate3=true := by decide

theorem covers_native {n : Nat} {S : List Step} (h : covers n S=true) :
    attachedComplex.{u} n S = ⊤ := by
  ext a p
  change present n S (vertexCodes p)=true ↔ True
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨C,hC,support⟩ := realChain_support p
  exact present_mono support (List.all_eq_true.mp h C hC)

theorem whole_native {n : Nat} {S : List Step}
    (r : validReverse n [] S.reverse=true) (c : covers n S=true) :
    NativeHornFiltration (attachedComplex.{u} n [])
      (⊤ : (orderedNerve.{u} (Vertex n)).Subcomplex) := by
  simpa [covers_native c] using validReverse_native [] S.reverse r

/-- The native simplicial nerve of the full last-vertex ordinal cylinder
in dimensions zero through three extends every genuine Kan target map
from the whole subdivided bottom and all proper original face cylinders. -/
theorem cylinder_native {n : Nat} (h : n≤3) :
    NativeHornFiltration (attachedComplex.{u} n [])
      (⊤ : (orderedNerve.{u} (Vertex n)).Subcomplex) := by
  have e : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases e with rfl | rfl | rfl | rfl
  · exact whole_native certificate0_reverse certificate0_covers
  · exact whole_native certificate1_reverse certificate1_covers
  · exact whole_native certificate2_reverse certificate2_covers
  · exact whole_native certificate3_reverse certificate3_covers

theorem cylinder_extend {n : Nat} (h : n≤3) {K : SSet.{u}} [SSet.KanComplex K]
    (f : (attachedComplex.{u} n []).toSSet ⟶ K) :
    ∃ g : (⊤ : (orderedNerve.{u} (Vertex n)).Subcomplex).toSSet ⟶ K,
       SSet.inclusionOfLE le_top ≫ g=f :=
  (cylinder_native h).extend_map f

end SSet.OrderedCylinderCertificate
