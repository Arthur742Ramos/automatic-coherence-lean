module

public import Mathlib
public import AutomaticCoherence.MonicCarrierSliceRecovery

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal
namespace SSet
open SimplexCategory

private theorem fatCharacteristicAt_positive_eq {X : SSet.{u}} {a b : SimplexCategory}
    (x : X.obj (op a)) (y : X.obj (op b)) (p : a.toTopObj) (q : b.toTopObj)
    (pp : ∀ i, 0 < p.val i) (qp : ∀ i, 0 < q.val i)
    (e : X.fatCharacteristicAt a x p = X.fatCharacteristicAt b y q) :
    ∃ h : a=b, X.map (eqToHom h).op y=x ∧ toTopMap (eqToHom h) p=q := by
  induction a using SimplexCategory.rec with
  | mk n =>
    induction b using SimplexCategory.rec with
    | mk m =>
      let A : FatInterior X := ⟨⟨n,x⟩,⟨p,pp⟩⟩
      let B : FatInterior X := ⟨⟨m,y⟩,⟨q,qp⟩⟩
      have ee : A=B := (X.fatInteriorEquiv).injective e
      have nn : n=m := congrArg (fun w : FatInterior X => w.1.1) ee
      subst m
      have cell : A.1=B.1 := congrArg Sigma.fst ee
      have xy : x=y := eq_of_heq (Sigma.mk.inj_iff.mp cell).2
      subst y
      have pq : p=q := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp ee).2)
      subst q
      exact ⟨rfl,by simp,by simpa only [eqToHom_refl] using toTopMap_id_point (mk n) p⟩

private def flagTerminal_label {X : SSet.{u}} {n : Nat}
    (F : ComposableArrows (MonicCarrier X) n) :
    X.obj (op (flagTerminal F)) := (F.obj (Fin.last n)).occurrence.unop.2

/-- Transport a flag's occurrence coordinates to a common identified
terminal labelled carrier. Exact ordinal positions, not labels alone,
enter this formula. -/
private theorem flag_transport_profile {X : SSet.{u}} {n : Nat}
    (F : ComposableArrows (MonicCarrier X) n) {z : MonicCarrier X}
    (h : F.obj (Fin.last n)=z) (t : (mk n).toTopObj)
    (j : Fin (((MonicCarrier.ordinalFunctor X).obj z).len+1)) :
    (toTopMap ((MonicCarrier.ordinalFunctor X).map (eqToHom h)) (monicFlagNestedCoordinates F t)).val j =
      ∑ i ∈ Finset.univ.filter (fun i => j ∈ Finset.univ.image ((MonicCarrier.ordinalFunctor X).map
        (F.map (homOfLE (Fin.le_last i)) ≫ eqToHom h)).toOrderHom),
        t.val i * ((F.obj i).dimension+1 : NNReal)⁻¹ := by
  subst z
  simp only [eqToHom_refl,Category.comp_id]
  erw [CategoryTheory.Functor.map_id,toTopMap_id_point]
  exact flagOccurrence_scaledProfile F t j


private theorem ordinal_map_eqToHom {X : SSet.{u}} {a b : MonicCarrier X} (h : a=b) :
    (MonicCarrier.ordinalFunctor X).map (eqToHom h) =
    eqToHom (congrArg (MonicCarrier.ordinalFunctor X).obj h) := by
  subst b
  rw [eqToHom_refl,CategoryTheory.Functor.map_id]
  rfl

/-- The actual map from realized monic occurrence flags into the fat
realization is injective. This includes arbitrarily repeated simplex
labels, because nested coordinate positions and their weights recover
the entire labelled incidence flag, not just a vertex list. -/
theorem monicFlagToFat_injective (X : SSet.{u}) :
    Function.Injective X.monicFlagToFat := by
  let N := CategoryTheory.nerve (MonicCarrier X)
  let P := MonicCarrier.ordinalFunctor X
  intro u v e
  obtain ⟨n,F,t,eu,pt⟩ := N.exists_positive_nondegenerate_characteristic_preimage u
  obtain ⟨m,G,s,ev,ps⟩ := N.exists_positive_nondegenerate_characteristic_preimage v
  rw [←eu,←ev] at e
  erw [monicFlagToFat_characteristic,monicFlagToFat_characteristic] at e
  change X.fatCharacteristicAt (flagTerminal F.val) (flagTerminal_label F.val)
    (monicFlagNestedCoordinates F.val t) =
    X.fatCharacteristicAt (flagTerminal G.val) (flagTerminal_label G.val)
      (monicFlagNestedCoordinates G.val s) at e
  obtain ⟨h,label,coords⟩ := fatCharacteristicAt_positive_eq _ _ _ _
    (flagOccurrence_coordinate_positive F.val t pt)
    (flagOccurrence_coordinate_positive G.val s ps) e
  let z := G.val.obj (Fin.last m)
  rw [eqToHom_op] at label
  have terminalEq : F.val.obj (Fin.last n)=z := congrArg MonicCarrier.mk
    (congrArg op (Functor.Elements.ext z.occurrence.unop
      (F.val.obj (Fin.last n)).occurrence.unop (congrArg op h.symm) label).symm)
  have trOrd : P.map (eqToHom terminalEq)=eqToHom h := by
    exact ordinal_map_eqToHom terminalEq
  let C (i : Fin (n+1)) : Finset (Fin ((P.obj z).len+1)) :=
    Finset.univ.image (P.map (F.val.map (homOfLE (Fin.le_last i)) ≫ eqToHom terminalEq)).toOrderHom
  let D : Fin (m+1) → Finset (Fin ((P.obj z).len+1)) := flagOccurrences G.val
  have transportChain {k : Nat} (H : ComposableArrows (MonicCarrier X) k)
      {y : MonicCarrier X} (e : H.obj (Fin.last k)=y) :
      let A (i : Fin (k+1)) : Finset (Fin ((P.obj y).len+1)) :=
        Finset.univ.image (P.map (H.map (homOfLE (Fin.le_last i)) ≫ eqToHom e)).toOrderHom
      A (Fin.last k)=Finset.univ ∧ ((A 0).Nonempty) ∧
        (StrictMono (flagOccurrences H) → StrictMono A) := by
    subst y
    change _ ∧ _ ∧ _
    have eq : (fun i : Fin (k+1) =>
      Finset.univ.image (P.map (H.map (homOfLE (Fin.le_last i)) ≫ eqToHom rfl)).toOrderHom) =
      flagOccurrences H := by
      funext i
      rw [eqToHom_refl,Category.comp_id]
      rfl
    rw [eq]
    refine ⟨flagOccurrences_last H,Finset.card_pos.mp ?_,id⟩
    erw [flagOccurrences_card]
    omega
  obtain ⟨cl,cf,cs⟩ := transportChain F.val terminalEq
  have dl : D (Fin.last m)=Finset.univ := flagOccurrences_last G.val
  have df : (D 0).Nonempty := Finset.card_pos.mp (by change 0 < (flagOccurrences G.val 0).card; erw [flagOccurrences_card]; omega)
  let a (i : Fin (n+1)) := t.val i * ((F.val.obj i).dimension+1 : NNReal)⁻¹
  let b (i : Fin (m+1)) := s.val i * ((G.val.obj i).dimension+1 : NNReal)⁻¹
  have ae (i : Fin (n+1)) : 0 < a i := mul_pos (pt _) (by positivity)
  have be (i : Fin (m+1)) : 0 < b i := mul_pos (ps _) (by positivity)
  have profile (j : Fin ((P.obj z).len+1)) :
      (∑ i ∈ Finset.univ.filter (fun i => j ∈ C i), a i) =
       ∑ i ∈ Finset.univ.filter (fun i => j ∈ D i), b i := by
    have eq := congrArg (fun q : (P.obj z).toTopObj => q.val j) coords
    dsimp only at eq
    erw [←trOrd,flag_transport_profile F.val terminalEq t j,
      flagOccurrence_scaledProfile G.val s j] at eq
    exact eq
  obtain ⟨nm,CD,ab⟩ := FiniteBarycentricRankRecovery.weighted_nested_faces_injective (n := n) (m := m) C D cl dl
    (cs (flagOccurrences_strict F)) (flagOccurrences_strict G) cf df a b ae be profile
  subst m
  have fg : F.val=G.val := MonicCarrier.flags_eq_of_terminal_ranges F.val G.val
    (eqToHom terminalEq) (𝟙 _) (by
      intro i
      rw [Category.comp_id]
      have eq := congrArg (fun S => (S i : Set (Fin ((P.obj z).len+1)))) (eq_of_heq CD)
      change (↑(C i) : Set _) = (↑(D i) : Set (Fin ((P.obj z).len+1))) at eq
      simp only [C,D,flagOccurrences,Finset.coe_image,Finset.coe_univ,Set.image_univ] at eq
      erw [Finset.coe_image,Finset.coe_univ,Set.image_univ] at eq
      exact eq)
  have FG : F=G := Subtype.ext fg
  subst G
  have ts : t=s := by
    apply toTopObj.ext
    funext i
    have sf : a i=b i := congrFun (eq_of_heq ab) i
    change t.val i * ((F.val.obj i).dimension+1 : NNReal)⁻¹ =
      s.val i * ((F.val.obj i).dimension+1 : NNReal)⁻¹ at sf
    exact mul_right_cancel₀ (by positivity) sf
  rw [←eu,←ev,ts]

end SSet
