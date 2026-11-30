module

public import Mathlib
public import AutomaticCoherence.OrderedCylinderPoset

@[expose] public section

open CategoryTheory Opposite
namespace SSet.OrderedCylinderCertificate
universe u

/-- The old complex, together with the downward closure of all charts
already attached. The argument may repeat vertices (degenerate simplices). -/
def present (n : Nat) (prior : List Step) (C : List Nat) : Bool :=
  oldChain n C || prior.any (fun s => subsetChain C s.upper)

theorem subsetChain_iff {A B : List Nat} :
    subsetChain A B=true ↔ ∀ x∈A, x∈B := by
  simp [subsetChain,List.all_eq_true]

theorem oldChain_mono {n : Nat} {A B : List Nat} (h : ∀ x∈A, x∈B) :
    oldChain n B=true → oldChain n A=true := by
  simp only [oldChain,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,Bool.not_eq_true']
  rintro (lower | ⟨i, hi, missing⟩)
  · exact Or.inl (fun x hx => lower x (h x hx))
  · refine Or.inr ⟨i,hi,?_⟩
    apply Bool.eq_false_of_not_eq_true
    simp only [List.any_eq_true]
    rintro ⟨v,hv,hbit⟩
    have : (B.any (fun v => originalSlot n v i))=true :=
      List.any_eq_true.mpr ⟨v,h v hv,hbit⟩
    rw [missing] at this
    cases this

theorem present_mono {n : Nat} {prior : List Step} {A B : List Nat}
    (h : ∀ x∈A, x∈B) : present n prior B=true → present n prior A=true := by
  simp only [present,Bool.or_eq_true,List.any_eq_true,subsetChain_iff]
  rintro (old | ⟨s,hs,sub⟩)
  · exact Or.inl (oldChain_mono h old)
  · exact Or.inr ⟨s,hs,fun x hx => sub x (h x hx)⟩

def vertexCodes {n : Nat} {a : SimplexCategoryᵒᵖ}
    (p : (orderedNerve.{u} (Vertex n)).obj a) : List Nat :=
  List.ofFn (fun j => (p.down j).val)

def attachedComplex (n : Nat) (prior : List Step) :
    (orderedNerve.{u} (Vertex n)).Subcomplex where
  obj _ := {p | present n prior (vertexCodes p)=true}
  map f p h := by
    change present n prior (vertexCodes ((orderedNerve (Vertex n)).map f p))=true
    apply present_mono _ h
    intro v hv
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hv
    exact List.mem_ofFn.mpr ⟨f.unop.toOrderHom j,hj⟩

/-- Check the oriented old intersection directly, rather than rely on a
geometric picture of reverse elementary collapse. -/
def eligible (n : Nat) (s : Step) : Bool :=
  2 ≤ s.upper.length && s.drop < s.upper.length &&
  s.upper.all (fun v => 0 < v && v < base n+n+1) &&
  (List.range s.upper.length).all (fun i => (List.range s.upper.length).all (fun j =>
    !(i < j) || ltCode n (s.upper[i]?.getD 0) (s.upper[j]?.getD 0)))

def hornIntersection (n : Nat) (prior : List Step) (s : Step) : Bool :=
  eligible n s &&
  !present n prior (s.upper.eraseIdx s.drop) &&
  (List.range s.upper.length).all
    (fun j => j == s.drop || present n prior (s.upper.eraseIdx j))

def validReverse (n : Nat) (prior : List Step) : List Step → Bool
  | [] => true
  | s::rest => hornIntersection n prior s && validReverse n (s::prior) rest

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem certificate0_reverse : validReverse 0 [] certificate0.reverse=true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem certificate1_reverse : validReverse 1 [] certificate1.reverse=true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem certificate2_reverse : validReverse 2 [] certificate2.reverse=true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem certificate3_reverse : validReverse 3 [] certificate3.reverse=true := by decide

end SSet.OrderedCylinderCertificate
