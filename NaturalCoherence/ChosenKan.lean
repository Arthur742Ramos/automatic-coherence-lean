import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Chosen Kan complexes and strict maps

A *chosen Kan complex* is a simplicial set (Mathlib's `SSet`, in a fixed universe) together
with one specified filler for every ordinary horn `Λ[n + 1, i] ⟶ X` (all `n ≥ 0`, all
`0 ≤ i ≤ n + 1`, i.e. every horn of dimension `≥ 1`). No uniqueness and no naturality of the
filler function is assumed.  A map is *strict* when it preserves the chosen fillers.

This is the notion of an algebraic Kan complex (algebraic fibrant object for the set of all
horn inclusions). Unlike the repository's `HigherLambdaModel.Lambda.ExtensionalKan.StrictKanComplex`
(which imposes *uniqueness* of fillers) nothing here trivializes the coherence question.
-/

open CategoryTheory Limits Simplicial SSet

universe u

namespace NaturalCoherence

/-- An ordinary horn `Λ[n + 1, i] ⟶ X` in a simplicial set, packaged with its dimension
data. -/
structure HornIn (X : SSet.{u}) : Type u where
  n : ℕ
  i : Fin (n + 2)
  map : (Λ[n + 1, i] : SSet.{u}) ⟶ X

/-- A chosen Kan complex: a simplicial set with one chosen filler for every ordinary horn
of dimension `≥ 1`. -/
structure ChosenKan : Type (u + 1) where
  /-- The underlying simplicial set. -/
  X : SSet.{u}
  /-- The chosen filler of a horn. -/
  fill : ∀ {n : ℕ} {i : Fin (n + 2)}, ((Λ[n + 1, i] : SSet.{u}) ⟶ X) → (Δ[n + 1] ⟶ X)
  /-- The chosen filler extends the horn. -/
  fill_spec : ∀ {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ X),
    Λ[n + 1, i].ι ≫ fill h = h

namespace ChosenKan

attribute [reassoc (attr := simp)] fill_spec

/-- A strict map of chosen Kan complexes: a simplicial map preserving the chosen fillers. -/
structure Hom (K L : ChosenKan.{u}) : Type u where
  /-- The underlying simplicial map. -/
  hom : K.X ⟶ L.X
  /-- Preservation of the chosen fillers. -/
  strict : ∀ {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ K.X),
    K.fill h ≫ hom = L.fill (h ≫ hom)

@[ext]
lemma Hom.ext' {K L : ChosenKan.{u}} {f g : Hom K L} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category ChosenKan.{u} where
  Hom := Hom
  id K := ⟨𝟙 _, fun h => by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun h => by
    rw [← Category.assoc, f.strict, g.strict, Category.assoc]⟩

@[simp] lemma id_hom (K : ChosenKan.{u}) : Hom.hom (𝟙 K) = 𝟙 K.X := rfl

@[simp] lemma comp_hom {K L M : ChosenKan.{u}} (f : K ⟶ L) (g : L ⟶ M) :
    Hom.hom (f ≫ g) = f.hom ≫ g.hom := rfl

@[ext]
lemma hom_ext {K L : ChosenKan.{u}} {f g : K ⟶ L} (h : f.hom = g.hom) : f = g :=
  Hom.ext' h

/-- The forgetful functor `U` from chosen Kan complexes and strict maps to simplicial sets. -/
@[simps]
def forget : ChosenKan.{u} ⥤ SSet.{u} where
  obj K := K.X
  map f := f.hom

/-- The underlying simplicial set of a chosen Kan complex is a Kan complex (in Mathlib's sense:
fibrant for the Kan–Quillen fibrations). -/
instance kanComplex (K : ChosenKan.{u}) : KanComplex K.X := by
  rw [KanComplex.iff]
  intro n i f hf
  exact ⟨K.fill hf.desc, fun j hj => by
    rw [← horn.ι_ι i j hj, Category.assoc, K.fill_spec, hf.ι_desc]⟩

/-- Conversely, every Kan complex admits a filler function (classical choice): the forgetful
functor is surjective on objects onto Kan complexes. -/
noncomputable def ofKanComplex (X : SSet.{u}) [KanComplex X] : ChosenKan.{u} where
  X := X
  fill h := (KanComplex.hornFilling h).choose
  fill_spec h := ((KanComplex.hornFilling h).choose_spec).symm

end ChosenKan

end NaturalCoherence
