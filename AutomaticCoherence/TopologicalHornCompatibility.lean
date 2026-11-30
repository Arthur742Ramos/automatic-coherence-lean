module

public import Mathlib
public import AutomaticCoherence.TopologicalHornGluing

@[expose] public section

open CategoryTheory
namespace SimplexCategory

theorem topFace_injective {n : Nat} (i : Fin (n+2)) :
    Function.Injective (toTopMap (δ i)) := by
  intro x y h
  apply toTopObj.ext
  funext j
  exact (topFace_atImage i x j).symm.trans
    ((congrArg (fun z : (mk (n+1)).toTopObj => z.val (i.succAbove j)) h).trans
      (topFace_atImage i y j))

private theorem topMap_comp_point {a b c : SimplexCategory} (f : a⟶b) (g : b⟶c)
    (x : a.toTopObj) : toTopMap (f≫g) x = toTopMap g (toTopMap f x) :=
  congrArg (fun h : nnToTop₀.obj a ⟶ nnToTop₀.obj c => h x) (nnToTop₀.map_comp f g)

private theorem topFace_pair {n : Nat} {i j : Fin (n+2)} (h : i≤j) (z : (mk n).toTopObj) :
    toTopMap (δ j.succ) (toTopMap (δ i) z) =
      toTopMap (δ i.castSucc) (toTopMap (δ j) z) := by
  rw [←topMap_comp_point, ←topMap_comp_point, δ_comp_δ h]

private theorem topFace_pair_preimage {n : Nat} {i j : Fin (n+2)} (h : i≤j)
    {x y : (mk (n+1)).toTopObj}
    (eq : toTopMap (δ i.castSucc) x = toTopMap (δ j.succ) y) :
    ∃ z : (mk n).toTopObj, toTopMap (δ j) z = x ∧ toTopMap (δ i) z = y := by
  have ht : i.castSucc < j.succ := by
    change i.val < j.val + 1
    exact Nat.lt_succ_of_le h
  have hh := congrArg (fun z : (mk (n+2)).toTopObj => z.val i.castSucc) eq
  change (toTopMap (δ i.castSucc) x).val i.castSucc = (toTopMap (δ j.succ) y).val i.castSucc at hh
  rw [topFace_omitted] at hh
  have hz := topFace_atImage j.succ y i
  rw [Fin.succAbove_of_castSucc_lt _ _ ht, ←hh] at hz
  obtain ⟨z,hz⟩ := topFace_image i y hz.symm
  refine ⟨z, topFace_injective i.castSucc ?_, hz⟩
  rw [←topFace_pair h z, hz, eq]

theorem facesAgree_zero {X : Type*} [TopologicalSpace X] (k : Fin 2)
    (face : (i : {i : Fin 2 // i≠k}) → C((mk 0).toTopObj,X)) :
    FacesAgree k face := by
  intro i j x y eq
  have hij : i=j := by
    apply Subtype.ext
    have hi := i.property
    have hj := j.property
    omega
  subst j
  rw [topFace_injective i.val eq]

/-- Algebraic face identities suffice for actual agreement on geometric
face intersections. The ordered pair intersection is the image of its
genuine common codimension-two face. -/
theorem facesAgree_of_pairs {n : Nat} {X : Type*} [TopologicalSpace X] (k : Fin (n+3))
    (face : (i : {i : Fin (n+3) // i≠k}) → C((mk (n+1)).toTopObj,X))
    (rel : ∀ (i j : Fin (n+2)) (_h : i≤j) (hi : i.castSucc≠k) (hj : j.succ≠k)
      (z : (mk n).toTopObj), face ⟨j.succ,hj⟩ (toTopMap (δ i) z) =
          face ⟨i.castSucc,hi⟩ (toTopMap (δ j) z)) : FacesAgree k face := by
  have left : ∀ (a b : Fin (n+3)) (ha : a≠k) (hb : b≠k),
      a<b → ∀ x y, toTopMap (δ a) x = toTopMap (δ b) y →
        face ⟨a,ha⟩ x = face ⟨b,hb⟩ y := by
    intro a b ha hb h x y eq
    let i : Fin (n+2) := ⟨a.val,by omega⟩
    let j : Fin (n+2) := ⟨b.val-1,by omega⟩
    have hue : i.castSucc=a := Fin.ext rfl
    have hve : j.succ=b := Fin.ext (by dsimp [j]; omega)
    have hij : i≤j := by change a.val ≤ b.val-1; omega
    have eq' : toTopMap (δ i.castSucc) x = toTopMap (δ j.succ) y := by rw [hue,hve,eq]
    have hi' : i.castSucc≠k := hue ▸ ha
    have hj' : j.succ≠k := hve ▸ hb
    obtain ⟨z,hx,hy⟩ := topFace_pair_preimage hij eq'
    have e := (rel i j hij hi' hj' z).symm
    rw [hx, hy] at e
    have ea : (⟨i.castSucc,hi'⟩ : {i : Fin (n+3) // i≠k}) = ⟨a,ha⟩ := Subtype.ext hue
    have eb : (⟨j.succ,hj'⟩ : {i : Fin (n+3) // i≠k}) = ⟨b,hb⟩ := Subtype.ext hve
    exact (congrArg (fun l => face l x) ea).symm.trans (e.trans (congrArg (fun l => face l y) eb))
  rintro ⟨a,ha⟩ ⟨b,hb⟩ x y eq
  rcases lt_trichotomy a b with h|rfl|h
  · exact left a b ha hb h x y eq
  · rw [topFace_injective a eq]
  · exact (left b a hb ha h y x eq.symm).symm

end SimplexCategory
