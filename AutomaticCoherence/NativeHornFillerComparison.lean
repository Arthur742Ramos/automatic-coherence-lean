module

public import Mathlib
public import AutomaticCoherence.HigherLambdaModel.Lambda.ExtensionalKanCore

@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan

/-- Two actual fillers of the same native horn, whose missing facet is
not the last, admit one explicit next-dimensional prism simplex. Its
last two faces are the original fillers; every other prescribed face is
the last-vertex degeneracy of the common facet. No uniqueness hypothesis
is used and the fillers may come from different choices. -/
theorem KanComplex.compareHornFillers_lastPrism (K : KanComplex) {n missing : Nat}
    (hm : missing≤n) (x y : K.Simplex (n+1))
    (common : ∀ j, j≤n+1 → j≠missing → K.face n j x = K.face n j y) :
    ∃ z : K.Simplex (n+2),
      K.face (n+1) (n+1) z = x ∧
      K.face (n+1) (n+2) z = y ∧
      (∀ j, j≤n → j≠missing →
        K.face (n+1) j z = K.degen n n (K.face n j x)) := by
  let ff (j : Nat) : K.Simplex (n+1) :=
    if j=n+1 then x else if j=n+2 then y else K.degen n n (K.face n j x)
  let H : Horn K.toSimplicialSet (n+1) missing :=
    { missing_le := by omega
      facet := fun j _ => ff j
      compatibility := by
        intro i j hi hj hmi hmj hij
        change K.face n i (ff j) = K.face n (j-1) (ff i)
        rcases Nat.eq_or_lt_of_le hj with hj|hj
        · subst j
          by_cases hei : i=n+1
          · subst i
            simpa [ff] using (common (n+1) (by omega) (by omega)).symm
          · have hi' : i≤n := by omega
            have hi1 : i≠n+1 := by omega
            have hi2 : i≠n+2 := by omega
            simp only [ff, if_neg (by omega : n+2 ≠ n+1), if_neg hi1, if_neg hi2]
            have hd : K.face n (n+2-1) (K.degen n n (K.face n i x)) = K.face n i x := by
              cases n with
              | zero => exact K.face_degen0_succ _
              | succ n => exact K.face_degen_succ _ _ (by omega)
            rw [hd]
            exact (common i (by omega) hmi).symm
        · by_cases hej : j=n+1
          · subst j
            have hi1 : i≠n+1 := by omega
            have hi2 : i≠n+2 := by omega
            simp only [ff,if_pos rfl,if_neg hi1,if_neg hi2]
            symm
            cases n with
            | zero => exact K.face_degen0_eq _
            | succ n => exact K.face_degen_eq _ _ (by omega)
          · have hj' : j≤n := by omega
            have hj1 : j≠n+1 := by omega
            have hj2 : j≠n+2 := by omega
            have hi1 : i≠n+1 := by omega
            have hi2 : i≠n+2 := by omega
            simp only [ff,if_neg hi1,if_neg hi2,if_neg hj1,if_neg hj2]
            cases n with
            | zero => omega
            | succ n =>
              have h₁ := K.face_degen_lt n (K.face (n+1) j x) (i:=i) (j:=n+1)
                (by omega) (by omega)
              have h₂ := K.face_degen_lt n (K.face (n+1) i x) (i:=j-1) (j:=n+1)
                (by omega) (by omega)
              rw [h₁,h₂]
              apply congrArg (K.degen n (n+1-1))
              have hface := K.face_face n x (i:=i) (j:=j-1) (by omega) (by omega)
              have he : j-1+1=j := by omega
              rw [he] at hface
              exact hface }
  refine ⟨K.fill H,?_,?_,?_⟩
  · simpa [H,ff] using (K.fill_spec H (i:=n+1) (by omega) (by omega))
  · have hne : n+2≠n+1 := by omega
    simpa [H,ff,hne] using (K.fill_spec H (i:=n+2) (by omega) (by omega))
  · intro j hj h
    have h1 : j≠n+1 := by omega
    have h2 : j≠n+2 := by omega
    simpa [H,ff,h1,h2] using (K.fill_spec H (i:=j) (by omega) h)

/-- The missing facets themselves therefore admit a native comparison
whose last two faces are those exact facets. This reusable one-horn
operation is the local cancellation step for changing filler choices. -/
theorem KanComplex.compareHornFillers_missingFacets (K : KanComplex) {n missing : Nat}
    (hm : missing≤n) (x y : K.Simplex (n+1))
    (common : ∀ j, j≤n+1 → j≠missing → K.face n j x = K.face n j y) :
    ∃ T : K.Simplex (n+1),
      K.face n n T = K.face n missing x ∧
      K.face n (n+1) T = K.face n missing y := by
  obtain ⟨z,hx,hy,_⟩ := K.compareHornFillers_lastPrism hm x y common
  refine ⟨K.face (n+1) missing z, ?_, ?_⟩
  · rw [←hx]
    exact (K.face_face n z (i:=missing) (j:=n) hm (by omega)).symm
  · rw [←hy]
    exact (K.face_face n z (i:=missing) (j:=n+1) (by omega) (by omega)).symm


/-- Every remaining face of the extracted comparison is the last
degeneracy of the corresponding shared boundary of the missing facets.
The dimension parameter here is positive, unlike the endpoint-only lemma. -/
theorem KanComplex.compareHornFillers_missingFacets_exact (K : KanComplex) {n missing : Nat}
    (hm : missing≤n+1) (x y : K.Simplex (n+2))
    (common : ∀ j, j≤n+2 → j≠missing → K.face (n+1) j x = K.face (n+1) j y) :
    ∃ T : K.Simplex (n+2),
      K.face (n+1) (n+1) T = K.face (n+1) missing x ∧
      K.face (n+1) (n+2) T = K.face (n+1) missing y ∧
      (∀ i, i≤n → K.face (n+1) i T = K.degen n n (K.face n i (K.face (n+1) missing x))) := by
  obtain ⟨z,hx,hy,h⟩ := K.compareHornFillers_lastPrism hm x y common
  refine ⟨K.face (n+2) missing z, ?_, ?_, ?_⟩
  · rw [←hx]
    exact (K.face_face (n+1) z (i:=missing) (j:=n+1) hm (by omega)).symm
  · rw [←hy]
    exact (K.face_face (n+1) z (i:=missing) (j:=n+2) (by omega) (by omega)).symm
  · intro i hi
    by_cases hil : i < missing
    · have hm0 : missing-1+1=missing := by omega
      have h₁ := K.face_face (n+1) z (i:=i) (j:=missing-1) (by omega) (by omega)
      have h₂ := K.face_face n x (i:=i) (j:=missing-1) (by omega) (by omega)
      rw [hm0] at h₁ h₂
      rw [h₁,h i (by omega) (by omega)]
      have hd := K.face_degen_lt n (K.face (n+1) i x) (i:=missing-1) (j:=n+1)
        (by omega) (by omega)
      rw [hd]
      exact congrArg (K.degen n n) h₂.symm
    · have h₁ := K.face_face (n+1) z (i:=missing) (j:=i) (by omega) (by omega)
      have h₂ := K.face_face n x (i:=missing) (j:=i) (by omega) (by omega)
      rw [←h₁,h (i+1) (by omega) (by omega)]
      have hd := K.face_degen_lt n (K.face (n+1) (i+1) x) (i:=missing) (j:=n+1)
        (by omega) (by omega)
      rw [hd]
      exact congrArg (K.degen n n) h₂

end HigherLambdaModel.Lambda.ExtensionalKan
