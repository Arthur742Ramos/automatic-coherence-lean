module

public import Mathlib
public import AutomaticCoherence.HigherLambdaModel.Lambda.PinchedKan

@[expose] public section

/-! Functoriality on native simplicial maps, not maps preserving selected
Kan fillers. This is the simplicial part of the endpoint-fixed comparison
setup; it is not a weak-equivalence or geometric realization theorem. -/

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- A map between the repository's degreewise simplicial sets. The laws
are for exactly the same in-range operations as in SimplicialSet. -/
structure NativeSimplicialMap (S T : SimplicialSet) where
  simplex : (n : Nat) → S.Simplex n → T.Simplex n
  face_comm : ∀ n i, i ≤ n+1 → ∀ x : S.Simplex (n+1),
    simplex n (S.face n i x) = T.face n i (simplex (n+1) x)
  degen_comm : ∀ n i, i ≤ n → ∀ x : S.Simplex n,
    simplex (n+1) (S.degen n i x) = T.degen n i (simplex n x)

namespace NativeSimplicialMap

variable {S T U : SimplicialSet}

def id (S : SimplicialSet) : NativeSimplicialMap S S where
  simplex := fun _ x => x
  face_comm := fun _ _ _ _ => rfl
  degen_comm := fun _ _ _ _ => rfl

def comp (g : NativeSimplicialMap T U) (f : NativeSimplicialMap S T) : NativeSimplicialMap S U where
  simplex := fun n x => g.simplex n (f.simplex n x)
  face_comm := by
    intro n i hi x
    rw [f.face_comm n i hi, g.face_comm n i hi]
  degen_comm := by
    intro n i hi x
    rw [f.degen_comm n i hi, g.degen_comm n i hi]

private theorem ext (f g : NativeSimplicialMap S T)
    (h : ∀ n x, f.simplex n x = g.simplex n x) : f = g := by
  cases f; cases g
  have this := funext (fun n => funext (h n))
  cases this
  rfl

theorem firstVertex_natural (f : NativeSimplicialMap S T) (n : Nat) (x : S.Simplex n) :
    Pinched.firstVertex T n (f.simplex n x) = f.simplex 0 (Pinched.firstVertex S n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Pinched.firstVertex]
    rw [←f.face_comm n 1 (by omega), ih]

theorem constant_natural (f : NativeSimplicialMap S T) (b : S.Obj) (n : Nat) :
    f.simplex n (Pinched.constant S b n) = Pinched.constant T (f.simplex 0 b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Pinched.constant]
    rw [f.degen_comm n 0 (by omega), ih]

/-- Induced map on native endpoint-fixed pinched mapping complexes. -/
def pinched (f : NativeSimplicialMap S T) (a b : S.Obj) :
    NativeSimplicialMap (Pinched.simplicial S a b)
      (Pinched.simplicial T (f.simplex 0 a) (f.simplex 0 b)) where
  simplex := fun n x => ⟨f.simplex (n+1) x.val,
    (f.firstVertex_natural (n+1) x.val).trans (congrArg (f.simplex 0) x.property.1),
    by rw [←f.face_comm n 0 (by omega), x.property.2, f.constant_natural]⟩
  face_comm := by
    intro n i hi x
    apply Subtype.ext
    change f.simplex (n+1) ((Pinched.face S a b n i x).val) =
      (Pinched.face T (f.simplex 0 a) (f.simplex 0 b) n i _).val
    erw [Pinched.face_val _ _ _ _ _ _ hi, Pinched.face_val _ _ _ _ _ _ hi]
    exact f.face_comm (n+1) (i+1) (by omega) x.val
  degen_comm := by
    intro n i hi x
    apply Subtype.ext
    change f.simplex (n+2) ((Pinched.degen S a b n i x).val) =
      (Pinched.degen T (f.simplex 0 a) (f.simplex 0 b) n i _).val
    erw [Pinched.degen_val _ _ _ _ _ _ hi, Pinched.degen_val _ _ _ _ _ _ hi]
    exact f.degen_comm (n+1) (i+1) (by omega) x.val

@[simp] theorem pinched_id (S : SimplicialSet) (a b : S.Obj) :
    (id S).pinched a b = id (Pinched.simplicial S a b) := by
  apply ext
  intro n x
  apply Subtype.ext
  rfl

@[simp] theorem pinched_comp (g : NativeSimplicialMap T U) (f : NativeSimplicialMap S T)
    (a b : S.Obj) :
    (g.comp f).pinched a b =
      (g.pinched (f.simplex 0 a) (f.simplex 0 b)).comp (f.pinched a b) := by
  apply ext
  intro n x
  apply Subtype.ext
  rfl

end NativeSimplicialMap
end HigherLambdaModel.Lambda.ExtensionalKan
