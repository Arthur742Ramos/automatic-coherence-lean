module

public import Mathlib
public import AutomaticCoherence.RealizationCanonicalNormalization
public import AutomaticCoherence.SimplicialCarrierFlagLabelling

public import AutomaticCoherence.Compat.NNSimplex

@[expose] public section

open CategoryTheory Opposite Limits
namespace SimplexCategory

/-- Exact support-occurrence comparison. A map of presented geometric
points restricts uniquely to their positive supports; the restricted
map is epi because the target support is the exact image of the source
support. This is about the chosen coordinate lifts in their parent
simplices, not a claim that a geometric point alone determines a parent
occurrence. -/
theorem exists_unique_positive_occurrence_map {a b c : SimplexCategory}
    (f : a ⟶ c) (j : b ⟶ c) [Mono j]
    (p : a.toTopObj) (q : b.toTopObj)
    (pp : ∀ i, 0<p.val i) (pq : ∀ i, 0<q.val i)
    (e : toTopMap f p = toTopMap j q) :
    ∃! g : a ⟶ b, Epi g ∧ f = g ≫ j ∧ toTopMap g p = q := by
  have ranges := (barycentricSupport_range_of_positive f p pp).symm.trans
    (e ▸ barycentricSupport_range_of_positive j q pq)
  have ji : Function.Injective j.toOrderHom := mono_iff_injective.mp (inferInstance : Mono j)
  have jmono := j.toOrderHom.monotone.strictMono_of_injective ji
  have pre (i : Fin (a.len+1)) : ∃ t : Fin (b.len+1), j.toOrderHom t=f.toOrderHom i := by
    have h : f.toOrderHom i ∈ Set.range f.toOrderHom := ⟨i,rfl⟩
    rw [ranges] at h
    exact h
  choose g hg using pre
  let k : a ⟶ b := Hom.mk ⟨g,fun i i' h => jmono.le_iff_le.mp (by rw [hg,hg]; exact f.toOrderHom.monotone h)⟩
  have kcomp : f=k≫j := by
    apply Hom.ext
    apply OrderHom.ext
    funext i
    change f.toOrderHom i = j.toOrderHom (g i)
    exact (hg i).symm
  have ksurj : Function.Surjective k.toOrderHom := by
    intro t
    have ht : j.toOrderHom t ∈ Set.range j.toOrderHom := ⟨t,rfl⟩
    rw [←ranges] at ht
    obtain ⟨i,hi⟩ := ht
    exact ⟨i,ji ((hg i).trans hi)⟩
  have coord : toTopMap k p=q :=
    toTopMap_injective_of_mono j (by rw [←toTopMap_comp_point,←kcomp,e])
  refine ⟨k,⟨epi_iff_surjective.mpr ksurj,kcomp,coord⟩,?_⟩
  intro l hl
  exact (cancel_mono j).mp (hl.2.1.symm.trans kcomp)

/-- Exact comparison for a restriction of one parent occurrence to
another. Here the mono maps record actual positions and can distinguish
multiple occurrences of the same underlying simplex label. -/
theorem exists_unique_supported_map {a b c d : SimplexCategory}
    (f : a ⟶ b) (i : c ⟶ a) (j : d ⟶ b) [Mono j]
    (p : c.toTopObj) (q : d.toTopObj)
    (pp : ∀ k, 0<p.val k) (pq : ∀ k, 0<q.val k)
    (e : toTopMap f (toTopMap i p) = toTopMap j q) :
    ∃! g : c ⟶ d, Epi g ∧ i ≫ f = g ≫ j ∧ toTopMap g p = q :=
  exists_unique_positive_occurrence_map (i≫f) j p q pp pq
    ((toTopMap_comp_point i f p).trans e)

/-- Exact support occurrences compose. This is the coherence equation
needed when positive supports are restricted along source-face chains. -/
theorem supported_map_comp {a b c a' b' c' : SimplexCategory}
    (i : a' ⟶ a) (j : b' ⟶ b) (l : c' ⟶ c) [Mono l]
    (f : a ⟶ b) (g : b ⟶ c) (f' : a' ⟶ b') (g' : b' ⟶ c') (h' : a' ⟶ c')
    (sq₁ : i≫f=f'≫j) (sq₂ : j≫g=g'≫l) (both : i≫(f≫g)=h'≫l) :
    h' = f'≫g' := by
  apply (cancel_mono l).mp
  rw [←both,←Category.assoc,sq₁,Category.assoc,sq₂,Category.assoc]

end SimplexCategory
