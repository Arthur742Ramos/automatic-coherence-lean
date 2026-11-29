module
public import BooleanHorn
@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- The specified pentagon front contracts for arbitrary paths using the
given horn fillers, with no extra front seed and no replacement of the
chosen operations. -/
theorem selected_front_contracts (K : KanComplex)
    {a b c d e : K.Obj} (p : K.PathSpace a b) (q : K.PathSpace b c)
    (r : K.PathSpace c d) (s : K.PathSpace d e) :
    Nonempty (K.Path3 (K.pentagonInnerRightFrontPath2 p q r s)
      (K.reflPath2 (K.compPath q (K.compPath r s)))) ∧
    Nonempty (K.Path3
      (K.transPath2
        (K.associatorPath2 (K.compPath p q) r s)
        (K.associatorPath2 p q (K.compPath r s)))
      (K.transPath2
        (K.transPath2
          (K.whiskerRightPath2 (K.associatorPath2 p q r) s)
          (K.associatorPath2 p (K.compPath q r) s))
        (K.whiskerLeftPath2 p (K.associatorPath2 q r s)))) := by
  let pentagon := K.pentagonWitness_native p q r s
  exact ⟨⟨FixedRecipe.frontOfPentagon K p q r s pentagon⟩, ⟨pentagon⟩⟩

/-- In a concrete Kan complex the same front differs from reflexivity even
on identity paths. Its comparison needs a nondegenerate 3-simplex, and
its three displayed horn faces do not determine that simplex uniquely. -/
theorem selected_front_nontrivial :
    ∃ (K : KanComplex) (x : K.Obj),
      let p := K.reflPath x
      let target := K.reflPath2 (K.compPath p (K.compPath p p))
      let front := K.pentagonInnerRightFrontPath2 p p p p
      front ≠ target ∧
      (∀ (w : K.Path3 front target) (i : Nat), i ≤ 2 →
        ∀ t : K.Simplex 2, w.simplex ≠ K.degen 2 i t) ∧
      ∃ (w : K.Path3 front target) (alternative : K.Simplex 3),
        alternative ≠ w.simplex ∧
        ∀ i : Nat, i ≤ 3 → i ≠ 2 → K.face 2 i alternative = K.face 2 i w.simplex := by
  refine ⟨BooleanHorn.K, BooleanHorn.origin, BooleanHorn.front_ne_target, ?_, ?_⟩
  · intro w i hi t h
    have h0 := w.face0
    have h1 := w.face1.trans BooleanHorn.target_zero
    have h3 := w.face3.trans BooleanHorn.target_zero
    change BooleanHorn.K.face 2 0 w.simplex = BooleanHorn.zero 2 at h0
    have hz : t = BooleanHorn.zero 2 := by
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · rwa [h, BooleanHorn.K.face_degen_eq 1 t (i := 0) (by decide)] at h0
      · rwa [h, BooleanHorn.K.face_degen_eq 1 t (i := 1) (by decide)] at h1
      · rwa [h, BooleanHorn.K.face_degen_succ 1 t (i := 2) (by decide)] at h3
    have h2 := w.face2
    rw [h, hz] at h2
    exact BooleanHorn.front_ne_zero h2.symm
  · refine ⟨BooleanHorn.witness, BooleanHorn.zero 3, ?_, ?_⟩
    · exact (BooleanHorn.witness_nondegenerate 0 (by decide) (BooleanHorn.zero 2)).symm
    · intro i hi hn
      have h : i = 0 ∨ i = 1 ∨ i = 3 := by omega
      rcases h with rfl | rfl | rfl
      · exact BooleanHorn.w0.symm
      · exact BooleanHorn.w1.symm
      · exact BooleanHorn.w3.symm


#print axioms selected_front_contracts
#print axioms selected_front_nontrivial

end HigherLambdaModel.Lambda.ExtensionalKan
