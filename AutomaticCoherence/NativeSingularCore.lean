module

public import Mathlib
public import AutomaticCoherence.RealizationPositiveNormalization
public import AutomaticCoherence.TopologicalHornCompatibility

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory
namespace HigherLambdaModel.Lambda.ExtensionalKan

def idx (bound i : Nat) : Fin (bound+1) :=
  if h : i≤bound then ⟨i,by omega⟩ else 0

@[simp] theorem idx_val {bound i : Nat} (h : i≤bound) :
    (idx bound i).val=i := by simp [idx,h]

theorem castSucc_val {n : Nat} (i : Fin n) : i.castSucc.val=i.val := rfl

def nativeSingularGeom {a b : SimplexCategory} (g : a ⟶ b) : C(a.toTopObj,b.toTopObj) :=
  ⟨SimplexCategory.toTopMap g,SimplexCategory.continuous_toTopMap g⟩

theorem geom_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    nativeSingularGeom (f≫g) = (nativeSingularGeom g).comp (nativeSingularGeom f) :=
  ContinuousMap.ext (SimplexCategory.toTopMap_comp_point f g)

theorem geom_id (a : SimplexCategory) : nativeSingularGeom (𝟙 a) = ContinuousMap.id _ :=
  ContinuousMap.ext (SimplexCategory.toTopMap_id_point a)

theorem geom_two {a b b' c : SimplexCategory} {T : Type*} [TopologicalSpace T]
    (f : a⟶b) (g : b⟶c) (f' : a⟶b') (g' : b'⟶c) (h : f≫g=f'≫g')
    (x : C(c.toTopObj,T)) :
    (x.comp (nativeSingularGeom g)).comp (nativeSingularGeom f) = (x.comp (nativeSingularGeom g')).comp (nativeSingularGeom f') := by
  rw [ContinuousMap.comp_assoc,ContinuousMap.comp_assoc,←geom_comp,←geom_comp,h]

theorem geom_cancel {a b : SimplexCategory} {T : Type*} [TopologicalSpace T]
    (f : a⟶b) (g : b⟶a) (h : f≫g=𝟙 a) (x : C(a.toTopObj,T)) :
    (x.comp (nativeSingularGeom g)).comp (nativeSingularGeom f) = x := by
  rw [ContinuousMap.comp_assoc,←geom_comp,h,geom_id,ContinuousMap.comp_id]

/-- Native singular simplices are actual continuous maps on the
standard barycentric simplices, with literal geometric face and
degeneracy maps at all in-range indices. -/
def nativeSingularSimplicial (T : Type) [TopologicalSpace T] : SimplicialSet where
  Simplex n := C((SimplexCategory.mk n).toTopObj,T)
  face n i x := x.comp (nativeSingularGeom (SimplexCategory.δ (idx (n+1) i)))
  degen n i x := x.comp (nativeSingularGeom (SimplexCategory.σ (idx n i)))
  face_degen0_eq x := by
    exact geom_cancel _ _ (SimplexCategory.δ_comp_σ_self (n:=0) (i:=(0 : Fin 1))) x
  face_degen0_succ x := by
    exact geom_cancel _ _ (SimplexCategory.δ_comp_σ_succ (n:=0) (i:=(0 : Fin 1))) x
  face_face n x := by
    intro i j hij hj
    let u := idx (n+1) i
    let v := idx (n+1) j
    have hu : u.val=i := idx_val (by omega)
    have hv : v.val=j := idx_val hj
    have he : idx (n+2) (j+1)=v.succ := Fin.ext (by rw [idx_val (by omega),Fin.val_succ,hv])
    have hf : idx (n+2) i=u.castSucc := Fin.ext (by rw [idx_val (by omega),castSucc_val,hu])
    rw [he,hf]
    exact geom_two _ _ _ _ (SimplexCategory.δ_comp_δ (i:=u) (j:=v) (by change u.val≤v.val; omega)) x
  face_degen_lt n x := by
    intro i j hij hj
    let u := idx (n+1) i
    let v := idx n (j-1)
    have hu : u.val=i := idx_val (by omega)
    have hv : v.val=j-1 := idx_val (by omega)
    have he : idx (n+2) i=u.castSucc := Fin.ext (by rw [idx_val (by omega),castSucc_val,hu])
    have hf : idx (n+1) j=v.succ := Fin.ext (by rw [idx_val hj,Fin.val_succ,hv]; omega)
    rw [he,hf]
    exact geom_two _ _ _ _
      (SimplexCategory.δ_comp_σ_of_le (i:=u) (j:=v) (by change u.val≤v.val; omega)) x
  face_degen_eq n x := by
    intro i hi
    let u := idx (n+1) i
    have h : idx (n+2) i=u.castSucc := Fin.ext (by rw [idx_val (by omega),castSucc_val,idx_val hi])
    rw [h]
    exact geom_cancel _ _ (SimplexCategory.δ_comp_σ_self (i:=u)) x
  face_degen_succ n x := by
    intro i hi
    let u := idx (n+1) i
    have h : idx (n+2) (i+1)=u.succ :=
      Fin.ext (by rw [idx_val (by omega),Fin.val_succ,idx_val hi])
    rw [h]
    exact geom_cancel _ _ (SimplexCategory.δ_comp_σ_succ (i:=u)) x
  face_degen_gt n x := by
    intro i j hji hi
    let u := idx (n+1) (i-1)
    let v := idx n j
    have hu : u.val=i-1 := idx_val (by omega)
    have hv : v.val=j := idx_val (by omega)
    have he : idx (n+2) i=u.succ := Fin.ext (by rw [idx_val hi,Fin.val_succ,hu]; omega)
    have hf : idx (n+1) j=v.castSucc := Fin.ext (by rw [idx_val (by omega),castSucc_val,hv])
    rw [he,hf]
    exact geom_two _ _ _ _
      (SimplexCategory.δ_comp_σ_of_gt (i:=u) (j:=v) (by change v.val < u.val; omega)) x
  degen_degen n x := by
    intro i j hij hj
    let u := idx n i
    let v := idx n j
    have hu : u.val=i := idx_val (by omega)
    have hv : v.val=j := idx_val hj
    have he : idx (n+1) i=u.castSucc :=
      Fin.ext (by rw [idx_val (by omega),castSucc_val,hu])
    have hf : idx (n+1) (j+1)=v.succ :=
      Fin.ext (by rw [idx_val (by omega),Fin.val_succ,hv])
    rw [he,hf]
    exact geom_two _ _ _ _
      (SimplexCategory.σ_comp_σ (i:=u) (j:=v) (by change u.val≤v.val; omega)).symm x

theorem nativeSingular_face_apply (T : Type) [TopologicalSpace T]
    (n : Nat) (j : Fin (n+2)) (f : C((SimplexCategory.mk (n+1)).toTopObj,T))
    (p : (SimplexCategory.mk n).toTopObj) :
    (show C((SimplexCategory.mk n).toTopObj,T) from (nativeSingularSimplicial T).face n j.val f) p =
      f (SimplexCategory.toTopMap (SimplexCategory.δ j) p) := by
  show f (SimplexCategory.toTopMap (SimplexCategory.δ (idx (n+1) j.val)) p) = _
  have e : idx (n+1) j.val=j := Fin.ext (idx_val (by have := j.isLt; omega))
  rw [e]

theorem nativeSingular_degen_apply (T : Type) [TopologicalSpace T]
    (n : Nat) (j : Fin (n+1)) (f : C((SimplexCategory.mk n).toTopObj,T))
    (p : (SimplexCategory.mk (n+1)).toTopObj) :
    (show C((SimplexCategory.mk (n+1)).toTopObj,T) from (nativeSingularSimplicial T).degen n j.val f) p =
      f (SimplexCategory.toTopMap (SimplexCategory.σ j) p) := by
  show f (SimplexCategory.toTopMap (SimplexCategory.σ (idx n j.val)) p) = _
  have e : idx n j.val=j := Fin.ext (idx_val (by have := j.isLt; omega))
  rw [e]

end HigherLambdaModel.Lambda.ExtensionalKan
