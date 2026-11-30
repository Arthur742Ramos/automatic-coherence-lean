module

public import Mathlib
public import AutomaticCoherence.HigherLambdaModel.Lambda.FixedRecipeBoundaries

@[expose] public section

namespace HigherLambdaModel.Lambda.ExtensionalKan
namespace Pinched

/-- The initial vertex, obtained by repeatedly dropping vertex one. -/
def firstVertex (S : SimplicialSet) : (n : Nat) → S.Simplex n → S.Obj
  | 0, x => x
  | n + 1, x => firstVertex S n (S.face n 1 x)

theorem firstVertex_face (S : SimplicialSet) (n : Nat) (x : S.Simplex (n+1))
    {i : Nat} (hi : 1 ≤ i) (hn : i ≤ n+1) :
    firstVertex S n (S.face n i x) = firstVertex S (n+1) x := by
  induction n generalizing i with
  | zero =>
    have : i = 1 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases eq : i = 1
    · subst i
      rfl
    · have h := S.face_face n x (i := 1) (j := i-1) (by omega) (by omega)
      rw [show i-1+1=i by omega] at h
      simp only [firstVertex]
      rw [h]
      exact ih (S.face (n+1) 1 x) (i := i-1) (by omega) (by omega)

theorem firstVertex_degen (S : SimplicialSet) (n : Nat) (x : S.Simplex n)
    {i : Nat} (hi : 1 ≤ i) (hn : i ≤ n) :
    firstVertex S (n+1) (S.degen n i x) = firstVertex S n x := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    change firstVertex S (n+1) (S.face (n+1) 1 (S.degen (n+1) i x)) = _
    by_cases eq : i = 1
    · subst i
      rw [S.face_degen_eq n x (by omega)]
    · rw [S.face_degen_lt n x (by omega : 1 < i) hn]
      exact ih (S.face n 1 x) (i := i-1) (by omega) (by omega)

/-- A constant simplex formed by successive first degeneracies. -/
def constant (S : SimplicialSet) (b : S.Obj) : (n : Nat) → S.Simplex n
  | 0 => b
  | n+1 => S.degen n 0 (constant S b n)

theorem degen_constant (S : SimplicialSet) (b : S.Obj) (n i : Nat) (hi : i ≤ n) :
    S.degen n i (constant S b n) = constant S b (n+1) := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases hi0 : i = 0
    · subst i
      rfl
    · let j := i-1
      have hj : j+1=i := by dsimp [j]; omega
      have h := S.degen_degen n (constant S b n) (i:=0) (j:=j) (by omega) (by omega)
      rw [hj] at h
      change S.degen (n+1) i (S.degen n 0 (constant S b n)) = _
      rw [h, ih j (by omega)]
      rfl

theorem face_constant (S : SimplicialSet) (b : S.Obj) (n i : Nat) (hi : i ≤ n+1) :
    S.face n i (constant S b (n+1)) = constant S b n := by
  induction n generalizing i with
  | zero =>
    change S.face 0 i (S.degen 0 0 b) = b
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact S.face_degen0_eq b
    · exact S.face_degen0_succ b
  | succ n ih =>
    change S.face (n+1) i (S.degen (n+1) 0 (constant S b (n+1))) = _
    by_cases i0 : i = 0
    · subst i
      exact S.face_degen_eq n _ (by omega)
    by_cases i1 : i = 1
    · subst i
      exact S.face_degen_succ n _ (by omega)
    · rw [S.face_degen_gt n (constant S b (n+1)) (j:=0) (by omega) hi, ih _ (by omega)]
      rfl

/-- A native simplex of the left-pinched mapping space. -/
def Cell (S : SimplicialSet) (a b : S.Obj) (n : Nat) :=
  {x : S.Simplex (n+1) // firstVertex S (n+1) x = a ∧ S.face n 0 x = constant S b n}

def face (S : SimplicialSet) (a b : S.Obj) (n i : Nat)
    (x : Cell S a b (n+1)) : Cell S a b n := by
  let j := min i (n+1)
  have hj : j ≤ n+1 := Nat.min_le_right _ _
  refine ⟨S.face (n+1) (j+1) x.val, ?_, ?_⟩
  · exact (firstVertex_face S (n+1) x.val (by omega) (by omega)).trans x.property.1
  · rw [S.face_face n x.val (i:=0) (j:=j) (by omega) hj, x.property.2]
    exact face_constant S b n j hj

def degen (S : SimplicialSet) (a b : S.Obj) (n i : Nat)
    (x : Cell S a b n) : Cell S a b (n+1) := by
  let j := min i n
  have hj : j ≤ n := Nat.min_le_right _ _
  refine ⟨S.degen (n+1) (j+1) x.val, ?_, ?_⟩
  · exact (firstVertex_degen S (n+1) x.val (by omega) (by omega)).trans x.property.1
  · rw [S.face_degen_lt n x.val (i:=0) (j:=j+1) (by omega) (by omega), x.property.2]
    simpa using degen_constant S b n j hj

theorem face_val (S : SimplicialSet) (a b : S.Obj) (n i : Nat)
    (x : Cell S a b (n+1)) (h : i≤n+1) :
    (face S a b n i x).val = S.face (n+1) (i+1) x.val := by
  simp [face, Nat.min_eq_left h]

theorem degen_val (S : SimplicialSet) (a b : S.Obj) (n i : Nat)
    (x : Cell S a b n) (h : i≤n) :
    (degen S a b n i x).val = S.degen (n+1) (i+1) x.val := by
  simp [degen, Nat.min_eq_left h]

/-- Degree-shifted native pinched mapping simplicial set. The index clamp is
only used to totalize the repository's out-of-range operations. -/
def simplicial (S : SimplicialSet) (a b : S.Obj) : SimplicialSet where
  Simplex := Cell S a b
  face := face S a b
  degen := degen S a b
  face_degen0_eq := by
    intro x; apply Subtype.ext
    rw [face_val _ _ _ _ _ _ (by omega), degen_val _ _ _ _ _ _ (by omega)]
    exact S.face_degen_eq 0 x.val (by omega)
  face_degen0_succ := by
    intro x; apply Subtype.ext
    rw [face_val _ _ _ _ _ _ (by omega), degen_val _ _ _ _ _ _ (by omega)]
    exact S.face_degen_succ 0 x.val (by omega)
  face_face := by
    intro n x i j hij hj; apply Subtype.ext
    repeat rw [face_val _ _ _ _ _ _ (by omega)]
    exact S.face_face (n+1) x.val (i:=i+1) (j:=j+1) (by omega) (by omega)
  face_degen_lt := by
    intro n x i j hij hj; apply Subtype.ext
    repeat first | rw [face_val _ _ _ _ _ _ (by omega)] | rw [degen_val _ _ _ _ _ _ (by omega)]
    have h := S.face_degen_lt (n+1) x.val (i:=i+1) (j:=j+1) (by omega) (by omega)
    rwa [show j+1-1=j-1+1 by omega] at h
  face_degen_eq := by
    intro n x i hi; apply Subtype.ext
    rw [face_val _ _ _ _ _ _ (by omega), degen_val _ _ _ _ _ _ (by omega)]
    exact S.face_degen_eq (n+1) x.val (i:=i+1) (by omega)
  face_degen_succ := by
    intro n x i hi; apply Subtype.ext
    rw [face_val _ _ _ _ _ _ (by omega), degen_val _ _ _ _ _ _ (by omega)]
    exact S.face_degen_succ (n+1) x.val (i:=i+1) (by omega)
  face_degen_gt := by
    intro n x i j hji hi; apply Subtype.ext
    repeat first | rw [face_val _ _ _ _ _ _ (by omega)] | rw [degen_val _ _ _ _ _ _ (by omega)]
    have h := S.face_degen_gt (n+1) x.val (i:=i+1) (j:=j+1) (by omega) (by omega)
    rwa [show i+1-1=i-1+1 by omega] at h
  degen_degen := by
    intro n x i j hle hj; apply Subtype.ext
    repeat rw [degen_val _ _ _ _ _ _ (by omega)]
    exact S.degen_degen (n+1) x.val (i:=i+1) (j:=j+1) (by omega) (by omega)

/-- Include face zero as the prescribed constant face and shift the missing
index by one. This is a horn in the original Kan complex. -/
def liftedHorn (S : SimplicialSet) (a b : S.Obj) {n k : Nat}
    (Λ : Horn (simplicial S a b) n k) : Horn S (n+1) (k+1) where
  missing_le := by have := Λ.missing_le; omega
  facet i hi := match i with
    | 0 => constant S b (n+1)
    | j+1 => (Λ.facet j (by omega)).val
  compatibility := by
    intro i j hi hj hmi hmj hij
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        change S.face n 0 (Λ.facet j (by omega)).val =
          S.face n (j+1-1) (constant S b (n+1))
        rw [(Λ.facet j (by omega)).property.2, face_constant S b n _ (by omega)]
      | succ i =>
        cases n with
        | zero => have := Λ.missing_le; omega
        | succ n =>
          have hmi' : i ≠ k := by omega
          have hmj' : j ≠ k := by omega
          have h := Λ.compatibility (i:=i) (j:=j) (by omega) (by omega) hmi' hmj' (by omega)
          have hh := congrArg (fun x : Cell S a b n => x.val) h
          change (face S a b n i (Λ.facet j hmj')).val =
            (face S a b n (j-1) (Λ.facet i hmi')).val at hh
          erw [face_val _ _ _ _ _ _ (by omega), face_val _ _ _ _ _ _ (by omega)] at hh
          change S.face (n+1) (i+1) (Λ.facet j hmj').val =
            S.face (n+1) (j+1-1) (Λ.facet i hmi').val
          rwa [show j-1+1=j+1-1 by omega] at hh

/-- Use the original chosen filler for the lifted horn, retaining both fixed
endpoints in every dimension, including pinched horns of dimension one. -/
def fill (K : KanComplex) (a b : K.Obj) {n k : Nat}
    (Λ : Horn (simplicial K.toSimplicialSet a b) n k) :
    Cell K.toSimplicialSet a b (n+1) := by
  let lifted := liftedHorn K.toSimplicialSet a b Λ
  let x := K.fill lifted
  let j := if k=0 then 1 else 0
  have jle : j ≤ n+1 := by dsimp [j]; split <;> omega
  have jne : j ≠ k := by dsimp [j]; split <;> omega
  have h0 : K.face (n+1) 0 x = constant K.toSimplicialSet b (n+1) :=
    K.fill_spec lifted (i:=0) (by omega) (by omega)
  have hj : K.face (n+1) (j+1) x = (Λ.facet j jne).val :=
    K.fill_spec lifted (i:=j+1) (by omega) (by omega)
  refine ⟨x, ?_, h0⟩
  calc
    firstVertex K.toSimplicialSet (n+2) x =
        firstVertex K.toSimplicialSet (n+1) (K.face (n+1) (j+1) x) :=
      (firstVertex_face K.toSimplicialSet (n+1) x (by omega) (by omega)).symm
    _ = a := by rw [hj]; exact (Λ.facet j jne).property.1

/-- The native chosen Kan structure on the left-pinched mapping space. -/
def kan (K : KanComplex) (a b : K.Obj) : KanComplex where
  toSimplicialSet := simplicial K.toSimplicialSet a b
  fill := fill K a b
  fill_spec := by
    intro n k Λ i hi hmi
    apply Subtype.ext
    change (face K.toSimplicialSet a b n i (fill K a b Λ)).val = (Λ.facet i hmi).val
    rw [face_val _ _ _ _ _ _ hi]
    exact K.fill_spec (liftedHorn K.toSimplicialSet a b Λ)
      (i:=i+1) (by omega) (by omega)

/-- A repository edge is exactly a vertex of its endpoint-fixed pinched
mapping Kan complex. -/
def vertex (K : KanComplex) {a b : K.Obj}
    (p : K.PathSpace a b) : (kan K a b).Obj :=
  ⟨p.simplex, p.source, p.target⟩

def fromVertex (K : KanComplex) {a b : K.Obj}
    (p : (kan K a b).Obj) : K.PathSpace a b :=
  ⟨p.val, p.property.1, p.property.2⟩

@[simp] theorem fromVertex_vertex (K : KanComplex) {a b : K.Obj} (p : K.PathSpace a b) :
    fromVertex K (vertex K p) = p := by cases p; rfl

@[simp] theorem vertex_fromVertex (K : KanComplex) {a b : K.Obj} (p : (kan K a b).Obj) :
    vertex K (fromVertex K p) = p := by cases p; rfl

/-- A repository Path2 is exactly an edge, with the original prescribed
endpoint edges as vertices, in the pinched mapping Kan complex. -/
def edge (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (η : K.Path2 p q) : (kan K a b).PathSpace (vertex K p) (vertex K q) := by
  have h : firstVertex K.toSimplicialSet 2 η.simplex = a := by
    rw [←firstVertex_face K.toSimplicialSet 1 η.simplex (i:=2) (by omega) (by omega), η.face2]
    exact p.source
  let cell : Cell K.toSimplicialSet a b 1 := ⟨η.simplex, h, η.face0⟩
  refine ⟨cell, ?_, ?_⟩
  · apply Subtype.ext
    change (face K.toSimplicialSet a b 0 1 cell).val = p.simplex
    erw [face_val _ _ _ _ _ _ (by omega)]
    exact η.face2
  · apply Subtype.ext
    change (face K.toSimplicialSet a b 0 0 cell).val = q.simplex
    erw [face_val _ _ _ _ _ _ (by omega)]
    exact η.face1

def fromEdge (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (η : (kan K a b).PathSpace (vertex K p) (vertex K q)) : K.Path2 p q := by
  refine ⟨η.simplex.val, η.simplex.property.2, ?_, ?_⟩
  · have h := congrArg (fun x : Cell K.toSimplicialSet a b 0 => x.val) η.target
    change (face K.toSimplicialSet a b 0 0 η.simplex).val = q.simplex at h
    erw [face_val _ _ _ _ _ _ (by omega)] at h; exact h
  · have h := congrArg (fun x : Cell K.toSimplicialSet a b 0 => x.val) η.source
    change (face K.toSimplicialSet a b 0 1 η.simplex).val = p.simplex at h
    erw [face_val _ _ _ _ _ _ (by omega)] at h; exact h

@[simp] theorem fromEdge_edge (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (η : K.Path2 p q) : fromEdge K (edge K η) = η := by cases η; rfl

@[simp] theorem edge_fromEdge (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (η : (kan K a b).PathSpace (vertex K p) (vertex K q)) : edge K (fromEdge K η) = η := by
  cases η with
  | mk simplex _ _ => cases simplex; rfl

theorem constant_two_eq_reflPath2 (K : KanComplex) (b : K.Obj) :
    constant K.toSimplicialSet b 2 = (K.reflPath2 (K.reflPath b)).simplex := by
  symm
  exact K.degen_degen 0 b (i:=0) (j:=0) (by omega) (by omega)

theorem reflEdge_val (K : KanComplex) {a b : K.Obj} (p : K.PathSpace a b) :
    ((kan K a b).reflPath (vertex K p)).simplex.val = (K.reflPath2 p).simplex := by
  change (degen K.toSimplicialSet a b 0 0 (vertex K p)).val = _
  erw [degen_val _ _ _ _ _ _ (by omega)]
  rfl

/-- Native paper convention: the pinched triangle has faces
(target edge, source edge, degenerate initial vertex). -/
abbrev RightTriangle (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (η θ : K.Path2 p q) :=
  (kan K a b).Triangle ((kan K a b).reflPath (vertex K p)) (edge K η) (edge K θ)

def triangle (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    {η θ : K.Path2 p q} (ξ : K.Path3 η θ) : RightTriangle K η θ := by
  have h : firstVertex K.toSimplicialSet 3 ξ.simplex = a := by
    rw [←firstVertex_face K.toSimplicialSet 2 ξ.simplex (i:=2) (by omega) (by omega), ξ.face2]
    exact (edge K η).simplex.property.1
  let cell : Cell K.toSimplicialSet a b 2 :=
    ⟨ξ.simplex, h, ξ.face0.trans (constant_two_eq_reflPath2 K b).symm⟩
  refine ⟨cell, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change (face K.toSimplicialSet a b 1 0 cell).val = θ.simplex
    erw [face_val _ _ _ _ _ _ (by omega)]
    exact ξ.face1
  · apply Subtype.ext
    change (face K.toSimplicialSet a b 1 1 cell).val = η.simplex
    erw [face_val _ _ _ _ _ _ (by omega)]
    exact ξ.face2
  · apply Subtype.ext
    change (face K.toSimplicialSet a b 1 2 cell).val = ((kan K a b).reflPath (vertex K p)).simplex.val
    erw [face_val _ _ _ _ _ _ (by omega)]; rw [reflEdge_val]
    exact ξ.face3

def fromTriangle (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    {η θ : K.Path2 p q} (τ : RightTriangle K η θ) : K.Path3 η θ := by
  refine ⟨τ.simplex.val, τ.simplex.property.2.trans (constant_two_eq_reflPath2 K b), ?_, ?_, ?_⟩
  · have h := congrArg (fun x : Cell K.toSimplicialSet a b 1 => x.val) τ.face0
    change (face K.toSimplicialSet a b 1 0 τ.simplex).val = θ.simplex at h
    erw [face_val _ _ _ _ _ _ (by omega)] at h; exact h
  · have h := congrArg (fun x : Cell K.toSimplicialSet a b 1 => x.val) τ.face1
    change (face K.toSimplicialSet a b 1 1 τ.simplex).val = η.simplex at h
    erw [face_val _ _ _ _ _ _ (by omega)] at h; exact h
  · have h := congrArg (fun x : Cell K.toSimplicialSet a b 1 => x.val) τ.face2
    change (face K.toSimplicialSet a b 1 2 τ.simplex).val = ((kan K a b).reflPath (vertex K p)).simplex.val at h
    erw [face_val _ _ _ _ _ _ (by omega)] at h; rwa [reflEdge_val] at h

@[simp] theorem fromTriangle_triangle (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    {η θ : K.Path2 p q} (ξ : K.Path3 η θ) : fromTriangle K (triangle K ξ) = ξ := by cases ξ; rfl

@[simp] theorem triangle_fromTriangle (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    {η θ : K.Path2 p q} (τ : RightTriangle K η θ) : triangle K (fromTriangle K τ) = τ := by
  cases τ with
  | mk simplex _ _ _ => cases simplex; rfl

theorem path3_iff_rightTriangle (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (η θ : K.Path2 p q) : Nonempty (K.Path3 η θ) ↔ Nonempty (RightTriangle K η θ) :=
  ⟨fun ⟨h⟩ => ⟨triangle K h⟩, fun ⟨h⟩ => ⟨fromTriangle K h⟩⟩

/-- Convert the source-degenerate triangle in the other direction. The
missing face of this horn initially has the reversed orientation; the
chosen Path2 inverse restores the prescribed direction. -/
def targetOrientationOfTriangle (K : KanComplex) {a b : K.Obj}
    {p q : K.PathSpace a b} (τ : K.Triangle (K.reflPath a) p q) :
    K.Path2 p q := by
  let target := K.reflPath2 p
  let source := K.sourceDegenerateTriangle p
  let Λ : Horn K.toSimplicialSet 2 0 :=
    { missing_le := by omega
      facet := fun i _ => if i=1 then target.simplex else if i=2 then source.simplex else τ.simplex
      compatibility := by
        intro i j hi hj hmi hmj hij
        have cases : (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=3) := by omega
        rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact source.face1.trans target.face1.symm
        · exact τ.face1.trans target.face2.symm
        · exact τ.face2.trans source.face2.symm }
  let σ := K.fill Λ
  have h1 : K.face 2 1 σ = target.simplex := K.fill_spec Λ (i:=1) (by omega) (by omega)
  have h2 : K.face 2 2 σ = source.simplex := K.fill_spec Λ (i:=2) (by omega) (by omega)
  have h3 : K.face 2 3 σ = τ.simplex := K.fill_spec Λ (i:=3) (by omega) (by omega)
  apply K.symmPath2
  refine ⟨K.face 2 0 σ, ?_, ?_, ?_⟩
  · calc
      _ = K.face 1 0 (K.face 2 1 σ) := (K.face_face 1 σ (i:=0) (j:=0) (by omega) (by omega)).symm
      _ = (K.reflPath b).simplex := h1 ▸ target.face0
  · calc
      _ = K.face 1 0 (K.face 2 2 σ) := (K.face_face 1 σ (i:=0) (j:=1) (by omega) (by omega)).symm
      _ = p.simplex := h2 ▸ source.face0
  · calc
      _ = K.face 1 0 (K.face 2 3 σ) := (K.face_face 1 σ (i:=0) (j:=2) (by omega) (by omega)).symm
      _ = q.simplex := h3 ▸ τ.face0

/-- Exact Path3 existence is equivalent to ordinary target-degenerate edge
homotopy in the native pinched mapping Kan complex. This does not identify
either relation with a geometric homotopy groupoid yet. -/
theorem path3_iff_pinchedPath2 (K : KanComplex) {a b : K.Obj} {p q : K.PathSpace a b}
    (η θ : K.Path2 p q) :
    Nonempty (K.Path3 η θ) ↔ Nonempty ((kan K a b).Path2 (edge K η) (edge K θ)) :=
  ⟨fun ⟨h⟩ => ⟨targetOrientationOfTriangle (kan K a b) (triangle K h)⟩,
   fun ⟨h⟩ => ⟨fromTriangle K ((kan K a b).sourceOrientationOfPath2 h)⟩⟩

end Pinched
end HigherLambdaModel.Lambda.ExtensionalKan
