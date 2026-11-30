module

public import Mathlib
public import AutomaticCoherence.FatStandardBlockNaturality
public import AutomaticCoherence.MonicFlagFatHomeomorphism
public import AutomaticCoherence.RealizationFullVertexNeighborhood

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite
open scoped BigOperators NNReal unitInterval
namespace SSet
universe u
open SimplexCategory

def simplexCoordinateBoundary (m : Nat) : Set (mk m).toTopObj :=
  {p | ∃ j, p.val j=0}

abbrev FatStandardFlagNerve (m : Nat) :=
  CategoryTheory.nerve (MonicCarrier (StdBlockSimplex.{u} m))

def standardCarrierOrdinal {m : Nat} (z : MonicCarrier (StdBlockSimplex.{u} m)) :
    z.occurrence.unop.1.unop ⟶ mk m :=
  stdSimplex.objEquiv z.occurrence.unop.2

private theorem standardCarrierOrdinal_comp {m : Nat}
    {a b : MonicCarrier (StdBlockSimplex.{u} m)} (f : a ⟶ b) :
    standardCarrierOrdinal a = carrierOrdinalMap f.val ≫ standardCarrierOrdinal b := by
  have h := carrierOrdinalMap_label f.val
  exact (congrArg stdSimplex.objEquiv h).symm

private theorem not_surj_of_arrow {m : Nat} {a b : MonicCarrier (StdBlockSimplex.{u} m)}
    (f : a ⟶ b) (h : ¬Function.Surjective (standardCarrierOrdinal b).toOrderHom) :
    ¬Function.Surjective (standardCarrierOrdinal a).toOrderHom := by
  intro E
  apply h
  intro j
  obtain ⟨i,hi⟩ := E j
  rw [standardCarrierOrdinal_comp f] at hi
  exact ⟨(carrierOrdinalMap f.val).toOrderHom i,hi⟩

/-- A vertex in the monic flag complex is marked bad precisely when
its coarse ordinal covers all coarse vertices. Other vertices belong
to the actual standard boundary. -/
noncomputable def standardFatFlagBad (m : Nat) :
    (FatStandardFlagNerve.{u} m).obj (op (mk 0)) → Bool := by
  classical
  exact fun F => decide (Function.Surjective (standardCarrierOrdinal (F.obj 0)).toOrderHom)

private theorem standardFatFlagBad_chart {m k : Nat}
    (F : ComposableArrows (MonicCarrier (StdBlockSimplex.{u} m)) k) (i : Fin (k+1)) :
    standardFatFlagBad.{u} m (@originalVertexAt (FatStandardFlagNerve.{u} m) (mk k) F i) = true ↔
      Function.Surjective (standardCarrierOrdinal (F.obj i)).toOrderHom := by
  classical
  unfold standardFatFlagBad
  exact decide_eq_true_iff

private theorem flagBadMass_zero_iff_terminal_not_surj {m k : Nat}
    (F : ComposableArrows (MonicCarrier (StdBlockSimplex.{u} m)) k) (t : (mk k).toTopObj)
    (pos : ∀ i, 0 < t.val i) :
    vertexBadMass t (standardFatFlagBad.{u} m ∘ @originalVertexAt (FatStandardFlagNerve.{u} m) (mk k) F) = 0 ↔
      ¬Function.Surjective (standardCarrierOrdinal (F.obj (Fin.last k))).toOrderHom := by
  classical
  constructor
  · intro h E
    have bad := (standardFatFlagBad_chart F (Fin.last k)).mpr E
    have bnd : t.val (Fin.last k) ≤ vertexBadMass t (standardFatFlagBad.{u} m ∘ @originalVertexAt (FatStandardFlagNerve.{u} m) (mk k) F) := by
      have e := Finset.single_le_sum
        (f := fun i : Fin (k+1) => t.val i*(if standardFatFlagBad.{u} m (@originalVertexAt (FatStandardFlagNerve.{u} m) (mk k) F i) then 1 else 0))
        (fun i (_ : i ∈ Finset.univ) => zero_le) (Finset.mem_univ (Fin.last k))
      simp only [bad,if_true,mul_one] at e; exact e
    rw [h] at bnd
    exact (not_lt_of_ge bnd (pos _))
  · intro E
    unfold vertexBadMass weightMass
    apply Finset.sum_eq_zero
    intro i _
    have h := not_surj_of_arrow (F.map (homOfLE (Fin.le_last i))) E
    have K : standardFatFlagBad.{u} m (@originalVertexAt (FatStandardFlagNerve.{u} m) (mk k) F i)=false :=
      Bool.eq_false_of_not_eq_true (fun H => h ((standardFatFlagBad_chart F i).mp H))
    simp [K]

private theorem standardFatProjection_characteristicAt {m : Nat} (a : SimplexCategory)
    (x : (StdBlockSimplex.{u} m).obj (op a)) (q : a.toTopObj) :
    standardFatProjection.{u} m ((StdBlockSimplex.{u} m).fatCharacteristicAt a x q) =
      toTopMap (stdSimplex.objEquiv x) q := by
  induction a using SimplexCategory.rec
  exact standardFatProjection_chart _ q

private theorem standard_projection_boundary_of_positive {a : SimplexCategory} {m : Nat}
    (f : a ⟶ mk m) (q : a.toTopObj) (pos : ∀ j, 0 < q.val j) :
    toTopMap f q ∈ simplexCoordinateBoundary m ↔ ¬Function.Surjective f.toOrderHom := by
  classical
  rw [Function.Surjective]
  push_neg
  change (∃ j, (toTopMap f q).val j=0) ↔ ∃ j, ∀ a, f.toOrderHom a ≠ j
  have H (j : Fin (m+1)) : 0 < (toTopMap f q).val j ↔ ∃ i, f.toOrderHom i=j := by
    rw [←mem_barycentricSupport,←Set.mem_range,←barycentricSupport_range_of_positive f q pos]
    rfl
  simp only [←not_exists,←H,not_lt,nonpos_iff_eq_zero]

/-- Under the *actual homeomorphism*, the inverse image of the
standard coarse boundary is exactly the zero bad-vertex-weight locus.
This is a full vertex subcomplex, not an approximate/open cover. -/
theorem standardFat_boundary_iff_badMass_zero (m : Nat)
    (p : SSet.nnToTop.obj (FatStandardFlagNerve.{u} m)) :
    standardFatProjection.{u} m ((StdBlockSimplex.{u} m).monicFlagFatHomeomorph p) ∈
      simplexCoordinateBoundary m ↔
      (FatStandardFlagNerve.{u} m).realizationBadMass (standardFatFlagBad m) p = 0 := by
  let X := StdBlockSimplex.{u} m
  let N := FatStandardFlagNerve.{u} m
  obtain ⟨k,F,t,rfl,pt⟩ := N.exists_positive_nondegenerate_characteristic_preimage p
  erw [monicFlagFatHomeomorph_apply,monicFlagToFat_characteristic,
    realizationBadMass_chart,standardFatProjection_characteristicAt]
  rw [flagBadMass_zero_iff_terminal_not_surj F.val t pt]
  apply standard_projection_boundary_of_positive
  exact flagOccurrence_coordinate_positive F.val t pt

end SSet
