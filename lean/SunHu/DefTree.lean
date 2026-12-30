import SunHu.DefLayout

/-! A binary prefix encoding of the occupied cells of a fixed-depth
quartering. Each occupied parent contributes the mask of its four
children. The coarsest cell contributes its own one-bit mask. -/
open Finset Real
open scoped Classical
noncomputable section
namespace SunHu.Defect.Tree

abbrev Cell := ℕ × ℕ
def parent (a : Cell) : Cell := (a.1/2,a.2/2)
def up (S : Finset Cell) := S.image parent
def child (a : Cell) : Finset Cell :=
  ((range 2 ×ˢ range 2).image (fun i => (2*a.1+i.1,2*a.2+i.2)))
def possible (S : Finset Cell) := S.biUnion child

theorem child_count (a : Cell) : (child a).card ≤ 4 :=
  card_image_le.trans (by simp)
theorem possible_count (S : Finset Cell) :
    (possible S).card ≤ 4*S.card := by
  apply card_biUnion_le.trans
  simpa [mul_comm] using sum_le_sum (s:=S) (fun a _ => child_count a)

theorem included (S : Finset Cell) : S ⊆ possible (up S) := by
  intro a ha
  refine mem_biUnion.mpr ⟨parent a,mem_image.mpr ⟨a,ha,rfl⟩,?_⟩
  apply mem_image.mpr
  refine ⟨(a.1%2,a.2%2),by simp;omega,?_⟩
  ext <;> simp [parent,Nat.div_add_mod]

def mask (U S : Finset Cell) := U.toList.map (fun x => decide (x ∈ S))
theorem mask_length (U S) : (mask U S).length = U.card :=
  by simp [mask]
theorem mask_unique {U S T : Finset Cell} (a : S ⊆ U) (b : T ⊆ U)
    (e : List.IsPrefix (mask U S) (mask U T)) : S = T := by
  have h := e.eq_of_length (by rw [mask_length,mask_length])
  rw [mask,mask,List.map_inj_left] at h
  ext z
  by_cases k : z ∈ U
  · simpa using h z (mem_toList.mpr k)
  · exact iff_of_false (mt (@a z) k) (mt (@b z) k)

def encode (n : ℕ) (S : Finset Cell) : List Bool :=
  match n with
  | 0 => mask {(0,0)} S
  | n+1 => encode n (up S) ++ mask (possible (up S)) S

def level (S : Finset Cell) : ℕ → Finset Cell
  | 0 => S
  | i+1 => up (level S i)

theorem up_level (S : Finset Cell) (i : ℕ) : level (up S) i = level S (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [level,ih,←level]

theorem length (n : ℕ) (S : Finset Cell) :
    (encode n S).length ≤ 1+4*∑ i ∈ range n, (level S (i+1)).card := by
  induction n generalizing S with
  | zero => simp [encode,mask_length]
  | succ n ih =>
    rw [encode,List.length_append,mask_length,sum_range_succ']
    have t := ih (up S)
    simp_rw [up_level] at t
    have k := possible_count (up S)
    change _ ≤ 1+4*((∑ i ∈ range n, (level S (i+1+1)).card)+(up S).card)
    omega

theorem prefix_eq (n : ℕ) {S T : Finset Cell}
    (s : level S n ⊆ {(0,0)}) (t : level T n ⊆ {(0,0)})
    (e : List.IsPrefix (encode n S) (encode n T)) : S = T := by
  induction n generalizing S T with
  | zero => exact mask_unique s t e
  | succ n ih =>
    rw [encode,encode] at e
    have a : level (up S) n ⊆ {(0,0)} := by rwa [up_level]
    have b : level (up T) n ⊆ {(0,0)} := by rwa [up_level]
    have l := List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans e)
      (List.prefix_append _ _)
    have z : up S = up T := l.elim (ih a b) (fun v => (ih b a v).symm)
    rw [z,List.prefix_append_right_inj] at e
    exact mask_unique (z ▸ included S) (included T) e

def Valid (n : ℕ) (S : Finset Cell) := level S n ⊆ {(0,0)}

def family {ι : Type*} (n : ℕ) (address : ι → Finset Cell)
    (inj : Function.Injective address) (valid : ∀ i, Valid n (address i)) : Code ι where
  word i := encode n (address i)
  inj := by
    intro i j e
    apply inj
    apply prefix_eq n (valid i) (valid j)
    dsimp only at e
    rw [e]
  free := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    dsimp only
    rw [prefix_eq n (valid i) (valid j) h]


theorem half_floor {a : ℝ} (h : 0 ≤ a) :
    ⌊(2:ℝ)*a⌋₊ / 2 = ⌊a⌋₊ := by
  have l : 2*⌊a⌋₊ ≤ ⌊(2:ℝ)*a⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le h) zero_le_two
  have u : ⌊(2:ℝ)*a⌋₊ < 2*(⌊a⌋₊+1) := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    linarith [Nat.lt_floor_add_one a]
  omega

variable {Γ : AddSubgroup LJ.Plane} {M : ℝ}
    (T : Lattice Γ M) (n : ℕ)
def pair {e : ℕ} (z : Lattice.Cells n e) : Cell := (z.1.val,z.2.val)
def tileIndex (e : ℕ) (x : LJ.Plane ⧸ Γ) : Cell := pair n (T.cells n e x)
def label (K : Finset (LJ.Plane ⧸ Γ)) := K.image (tileIndex T n 0)

theorem parent_index {e : ℕ} (h : e < n) (x : LJ.Plane ⧸ Γ) :
    parent (tileIndex T n e x) = tileIndex T n (e+1) x := by
  have q (a : ℝ) (p : 0 ≤ a) :
      ⌊(↑(Lattice.bins n e):ℝ)*a⌋₊/2 = ⌊(↑(Lattice.bins n (e+1)):ℝ)*a⌋₊ := by
    have g : Lattice.bins n e = 2*Lattice.bins n (e+1) := by
      unfold Lattice.bins
      rw [show n-e = n-(e+1)+1 by omega,pow_succ']
    rw [g,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,half_floor (by positivity)]
  exact Prod.ext (q _ (T.rep x).choose_spec.1.1) (q _ (T.rep x).choose_spec.2.1.1)

theorem occupied (K : Finset (LJ.Plane ⧸ Γ)) {e : ℕ} (h : e ≤ n) :
    level (label T n K) e = K.image (tileIndex T n e) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [level,ih (by omega),up,image_image]
    exact image_congr (fun x _ => parent_index T n h x)

theorem valid (K : Finset (LJ.Plane ⧸ Γ)) : Valid n (label T n K) := by
  unfold Valid
  rw [occupied T n K le_rfl]
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  have q : Lattice.bins n n = 1 := by simp [Lattice.bins]
  let z := T.cells n n y
  have l := z.1.isLt
  have u := z.2.isLt
  exact mem_singleton.mpr (Prod.ext (show z.1.val = 0 by omega) (show z.2.val = 0 by omega))

theorem code_length (K : Finset (LJ.Plane ⧸ Γ)) :
    ((encode n (label T n K)).length:ℝ) ≤ 1+4*Geometry.cells K (T.cells n) n := by
  have step (i : ℕ) (h : i ∈ range n) :
      ((level (label T n K) (i+1)).card:ℝ) ≤ (K.image (T.cells n (i+1))).card := by
    rw [occupied T n K (Nat.succ_le_of_lt (mem_range.mp h))]
    unfold tileIndex
    rw [show (fun x => pair n (T.cells n (i+1) x)) =
      (pair n) ∘ (T.cells n (i+1)) from rfl, ←image_image]
    exact Nat.cast_le.mpr card_image_le
  have t := (Nat.cast_le (α:=ℝ)).mpr (length n (label T n K))
  push_cast at t
  rw [Geometry.cells,sum_range_succ']
  linarith [sum_le_sum step,Nat.cast_nonneg (α:=ℝ) (K.image (T.cells n 0)).card]

end SunHu.Defect.Tree
