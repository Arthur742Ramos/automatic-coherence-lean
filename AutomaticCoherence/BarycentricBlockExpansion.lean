module

public import AutomaticCoherence.MonicCarrierFatRealization
public import Mathlib

@[expose] public section

open CategoryTheory
namespace SimplexCategory

private structure Blocks {n m : Nat} (_ : mk n ⟶ mk m) where
  tag : Fin (m+1) ⊕ Fin (n+1)

private def tagEquiv {n m : Nat} (f : mk n ⟶ mk m) :
    Blocks f ≃ (Fin (m+1) ⊕ Fin (n+1)) where
  toFun := Blocks.tag
  invFun := Blocks.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance {n m : Nat} (f : mk n ⟶ mk m) : Fintype (Blocks f) :=
  Fintype.ofEquiv _ (tagEquiv f).symm

private def blockKey {n m : Nat} (f : mk n ⟶ mk m) :
    Blocks f → Lex (Fin (m+1) × WithBot (Fin (n+1)))
  | ⟨.inl j⟩ => toLex (j,⊥)
  | ⟨.inr i⟩ => toLex (f.toOrderHom i,↑i)

private theorem blockKey_inj {n m : Nat} (f : mk n ⟶ mk m) :
    Function.Injective (blockKey f) := by
  rintro ⟨i⟩ ⟨j⟩ h
  have H := congrArg ofLex h
  cases i <;> cases j <;> simp [blockKey] at H ⊢ <;> tauto

private instance {n m : Nat} (f : mk n ⟶ mk m) : LinearOrder (Blocks f) :=
  LinearOrder.lift' (blockKey f) (blockKey_inj f)

private def expandedDimension (n m : Nat) := mk (m+1+n)

private noncomputable def blockOrder {n m : Nat} (f : mk n ⟶ mk m) :
    Fin ((expandedDimension n m).len+1) ≃o Blocks f :=
  Fintype.orderIsoFinOfCardEq _ (by
    rw [Fintype.card_congr (tagEquiv f)]
    change Fintype.card (Fin (m+1) ⊕ Fin (n+1)) = (m+1+n)+1
    simp [Fintype.card_sum,Nat.add_assoc])

private theorem old_strict {n m : Nat} (f : mk n ⟶ mk m) :
    StrictMono (fun i : Fin (n+1) => (⟨Sum.inr i⟩ : Blocks f)) := by
  intro i j lt
  change blockKey f ⟨.inr i⟩ < blockKey f ⟨.inr j⟩
  apply Prod.Lex.toLex_lt_toLex'.mpr
  exact ⟨f.toOrderHom.monotone lt.le,fun _ => WithBot.coe_lt_coe.mpr lt⟩

private theorem fresh_strict {n m : Nat} (f : mk n ⟶ mk m) :
    StrictMono (fun i : Fin (m+1) => (⟨Sum.inl i⟩ : Blocks f)) := by
  intro i j lt
  change blockKey f ⟨.inl i⟩ < blockKey f ⟨.inl j⟩
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl lt)

private def output {n m : Nat} (f : mk n ⟶ mk m) : Blocks f → Fin (m+1)
  | ⟨.inl i⟩ => i
  | ⟨.inr j⟩ => f.toOrderHom j

private theorem output_mono {n m : Nat} (f : mk n ⟶ mk m) : Monotone (output f) := by
  rintro ⟨i⟩ ⟨j⟩ h
  change blockKey f ⟨i⟩ ≤ blockKey f ⟨j⟩ at h
  cases i <;> cases j <;> exact (Prod.Lex.toLex_le_toLex'.mp h).1

/-- Insert one new occurrence at the start of each fibre, in the
resulting literal ordered carrier. -/
noncomputable def blockInsertOld {n m : Nat} (f : mk n ⟶ mk m) :
    mk n ⟶ expandedDimension n m :=
  Hom.mk ⟨fun i => (blockOrder f).symm ⟨.inr i⟩,
    (blockOrder f).symm.monotone.comp (old_strict f).monotone⟩

noncomputable def blockInsertFresh {n m : Nat} (f : mk n ⟶ mk m) :
    mk m ⟶ expandedDimension n m :=
  Hom.mk ⟨fun i => (blockOrder f).symm ⟨.inl i⟩,
    (blockOrder f).symm.monotone.comp (fresh_strict f).monotone⟩

noncomputable def blockProject {n m : Nat} (f : mk n ⟶ mk m) :
    expandedDimension n m ⟶ mk m :=
  Hom.mk ⟨fun i => output f (blockOrder f i),(output_mono f).comp (blockOrder f).monotone⟩

theorem blockInsertOld_mono {n m : Nat} (f : mk n ⟶ mk m) :
    Mono (blockInsertOld f) :=
  mono_iff_injective.mpr ((blockOrder f).symm.injective.comp (old_strict f).injective)

theorem blockInsertFresh_mono {n m : Nat} (f : mk n ⟶ mk m) :
    Mono (blockInsertFresh f) :=
  mono_iff_injective.mpr ((blockOrder f).symm.injective.comp (fresh_strict f).injective)

theorem blockInsertOld_project {n m : Nat} (f : mk n ⟶ mk m) :
    blockInsertOld f ≫ blockProject f = f := by
  apply Hom.ext; apply OrderHom.ext; funext i
  change output f ((blockOrder f) ((blockOrder f).symm ⟨.inr i⟩))=_
  rw [OrderIso.apply_symm_apply]
  rfl

theorem blockInsertFresh_project {n m : Nat} (f : mk n ⟶ mk m) :
    blockInsertFresh f ≫ blockProject f = 𝟙 _ := by
  apply Hom.ext; apply OrderHom.ext; funext i
  change output f ((blockOrder f) ((blockOrder f).symm ⟨.inl i⟩))=_
  rw [OrderIso.apply_symm_apply]
  rfl

private def liftBlock {n n' m : Nat} (g : mk n' ⟶ mk n) (f : mk n ⟶ mk m) :
    Blocks (g≫f) → Blocks f
  | ⟨.inl j⟩ => ⟨.inl j⟩
  | ⟨.inr i⟩ => ⟨.inr (g.toOrderHom i)⟩

private theorem liftBlock_monotone {n n' m : Nat} (g : mk n' ⟶ mk n)
    (f : mk n ⟶ mk m) : Monotone (liftBlock g f) := by
  rintro ⟨i⟩ ⟨j⟩ e
  change blockKey (g≫f) ⟨i⟩ ≤ blockKey (g≫f) ⟨j⟩ at e
  change blockKey f (liftBlock g f ⟨i⟩) ≤ blockKey f (liftBlock g f ⟨j⟩)
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      have H := Prod.Lex.toLex_le_toLex'.mp e
      exact Prod.Lex.toLex_le_toLex'.mpr ⟨H.1,fun _ => le_rfl⟩
    | inr b =>
      have h := Prod.Lex.toLex_le_toLex'.mp e
      apply Prod.Lex.toLex_le_toLex'.mpr
      exact ⟨h.1,fun _ => bot_le⟩
  | inr a =>
    cases j with
    | inl b =>
      have h := Prod.Lex.toLex_le_toLex.mp e
      rcases h with h|⟨_,h⟩
      · exact Prod.Lex.toLex_le_toLex.mpr (.inl h)
      · simp at h
    | inr b =>
      have h := Prod.Lex.toLex_le_toLex'.mp e
      apply Prod.Lex.toLex_le_toLex'.mpr
      exact ⟨h.1,fun k => WithBot.coe_le_coe.mpr
        (g.toOrderHom.monotone (WithBot.coe_le_coe.mp (h.2 k)))⟩

/-- Restrictions of original carriers lift to block expansions, fixing
the fresh occurrence of each output and carrying the original
occurrences along the given ordinal map. -/
noncomputable def blockMap {n n' m : Nat} (g : mk n' ⟶ mk n) (f : mk n ⟶ mk m) :
    expandedDimension n' m ⟶ expandedDimension n m :=
  Hom.mk ⟨fun i => (blockOrder f).symm (liftBlock g f (blockOrder (g≫f) i)),
    (blockOrder f).symm.monotone.comp ((liftBlock_monotone g f).comp (blockOrder (g≫f)).monotone)⟩

theorem blockMap_mono {n n' m : Nat} (g : mk n' ⟶ mk n) [Mono g] (f : mk n ⟶ mk m) :
    Mono (blockMap g f) := by
  apply mono_iff_injective.mpr
  have h : Function.Injective (liftBlock g f) := by
    rintro ⟨a⟩ ⟨b⟩ e
    have h := congrArg Blocks.tag e
    cases a <;> cases b <;> simp [liftBlock] at h ⊢
    · exact h
    · exact (mono_iff_injective.mp (inferInstance : Mono g)) h
  exact (blockOrder f).symm.injective.comp (h.comp (blockOrder (g≫f)).injective)

theorem blockMap_old {n n' m : Nat} (g : mk n' ⟶ mk n) (f : mk n ⟶ mk m) :
    blockInsertOld (g≫f) ≫ blockMap g f = g ≫ blockInsertOld f := by
  apply Hom.ext; apply OrderHom.ext; funext i
  change (blockOrder f).symm (liftBlock g f ((blockOrder (g≫f)) ((blockOrder (g≫f)).symm ⟨.inr i⟩))) = _
  rw [OrderIso.apply_symm_apply]
  rfl

theorem blockMap_fresh {n n' m : Nat} (g : mk n' ⟶ mk n) (f : mk n ⟶ mk m) :
    blockInsertFresh (g≫f) ≫ blockMap g f = blockInsertFresh f := by
  apply Hom.ext; apply OrderHom.ext; funext i
  change (blockOrder f).symm (liftBlock g f ((blockOrder (g≫f)) ((blockOrder (g≫f)).symm ⟨.inl i⟩))) = _
  rw [OrderIso.apply_symm_apply]
  rfl

theorem blockMap_project {n n' m : Nat} (g : mk n' ⟶ mk n) (f : mk n ⟶ mk m) :
    blockMap g f ≫ blockProject f = blockProject (g≫f) := by
  apply Hom.ext; apply OrderHom.ext; funext i
  change output f ((blockOrder f) ((blockOrder f).symm (liftBlock g f ((blockOrder (g≫f)) i)))) = _
  rw [OrderIso.apply_symm_apply]
  change output f (liftBlock g f ((blockOrder (g≫f)) i)) = output (g≫f) ((blockOrder (g≫f)) i)
  obtain ⟨s⟩ := (blockOrder (g≫f)) i
  cases s <;> rfl

end SimplexCategory
