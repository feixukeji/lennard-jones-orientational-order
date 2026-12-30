import SunHu.DefCells
import SunHu.Gain

/-! From the geometric record size to a bound uniform in the stage.
The constants in front of βW₊ and βI need not have the same dependence
on the fitting tolerance. -/
open Real Finset Filter
open scoped Classical
noncomputable section
namespace SunHu.Defect
namespace Geometry
variable (g : Geometry)

def M (β : ℝ) (j : ℕ) := 100*g.R β j
def levels (β : ℝ) := 1+log (g.R β 0)+log g.B+log β

theorem M_big {β : ℝ} (h : 1 ≤ β) (j : ℕ) : β ≤ g.M β j := by
  have a : β^2 ≤ g.R β j := Scale.lower (by linarith [g.growth]) β j
  unfold M
  nlinarith

theorem levels_ge {β : ℝ} (h : 1 ≤ β) : 1 ≤ g.levels β := by
  unfold levels
  linarith [log_nonneg h,log_nonneg (g.R_big h 0),log_nonneg (by linarith [g.growth] : 1 ≤ g.B)]

theorem logM {β S : ℝ} {j : ℕ} (h : 1 ≤ β) (one : 1 ≤ S) (hor : (j:ℝ)+1 ≤ 8*S) :
    log (g.M β j) ≤ 109*g.levels β*S := by
  have b := g.bpos
  have r := g.rp h 0
  have q : g.R β j = g.R β 0*g.B^j := by simp [R,Scale.R]
  rw [M,q,log_mul (by norm_num) (by positivity),log_mul r.ne' (by positivity),log_pow]
  have n := log_nonneg (by linarith [g.growth] : 1 ≤ g.B)
  have e := log_nonneg (g.R_big h 0)
  have a : log g.B ≤ g.levels β := by unfold levels; linarith [log_nonneg h]
  have d : log (g.R β 0) ≤ g.levels β := by unfold levels; linarith [log_nonneg h]
  have f := g.levels_ge h
  have p := le_mul_of_one_le_right (by linarith : 0 ≤ g.levels β) one
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100),
    mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) j),
    mul_le_mul_of_nonneg_right hor (zero_le_one.trans f)]

def factor (C : ℝ) (Z : ℕ) :=
  (2*C^2+4*C)*80*(Z+1)+109*C+(Z+1)

theorem factor_cost {C : ℝ} (c : 0 < C) (Z : ℕ) : 2*C ≤ factor C Z := by
  unfold factor
  linarith [show 0 ≤ (2*C^2+4*C)*80*((Z:ℝ)+1) by positivity,
    Nat.cast_nonneg (α:=ℝ) Z]

theorem overhead_bound {C β S k X : ℝ} {Z j : ℕ}
    (c : 0 < C) (h : 1 ≤ β) (one : 1 ≤ S) (hor : (j:ℝ)+1 ≤ 8*S)
    (cells : X ≤ 80*(Z+1)*(g.levels β)*S) (count : k ≤ (Z+1)*S) :
    2*C*(1+β/(g.M β j)^2) + (2*C^2+4*C)*X + C*log (g.M β j) + k*log β ≤
      factor C Z*(1+β/(g.M β j)^2) + Gain.overhead (factor C Z) β g.B*S := by
  have pos := zero_lt_one.trans_le h
  have l : log β ≤ g.levels β := by
    unfold levels
    linarith [log_nonneg (g.R_big h 0),log_nonneg (by linarith [g.growth] : 1 ≤ g.B)]
  have a := mul_le_mul_of_nonneg_right (factor_cost c Z) (by positivity : 0 ≤ 1+β/(g.M β j)^2)
  have b := mul_le_mul_of_nonneg_left cells (by positivity : 0 ≤ 2*C^2+4*C)
  have d := mul_le_mul_of_nonneg_left (g.logM h one hor) c.le
  have e := mul_le_mul count l (log_nonneg h)
    (by have := zero_lt_one.trans_le one; positivity)
  change _ ≤ factor C Z*_ + factor C Z*g.levels β*S
  unfold factor at *
  linarith

end Geometry

/-- The occupancy record K, its metric cells and its total number of
usable annuli. Only bounds local to a buffer or a single ball enter
the definition. The global coding estimates are derived below. -/
structure Layout (g : Geometry) (β : ℝ) (j Z : ℕ) where
  α : Type
  [metric : MetricSpace α]
  κ : ℕ → Type
  marks : Marks α
  live : (marks.active β g.B j).Nonempty
  fixed : Finset α
  buffer : g.Fixed β marks fixed Z
  cell : ∀ e, α → κ e
  grid : g.Grid fixed cell Z
  depth : ℕ
  size : (2:ℝ)^depth ≤ 200*g.R β j

attribute [instance] Layout.metric
namespace Layout
variable {g : Geometry} {β : ℝ} {j Z : ℕ} (u : Layout g β j Z)
def k : ℝ := u.fixed.card
def cells := Geometry.cells u.fixed u.cell u.depth
def W := u.marks.W
def V := u.marks.Wplus
def bands := g.usable u.marks β j
def I : ℝ := u.bands.card
def X := u.k + u.cells + u.W

theorem nn : 0 ≤ u.k ∧ 0 ≤ u.cells ∧ 0 ≤ u.I := by
  unfold cells Geometry.cells
  exact ⟨Nat.cast_nonneg _,sum_nonneg fun _ _ => Nat.cast_nonneg _,Nat.cast_nonneg _⟩

theorem positive : 1 ≤ u.W ∧ 1 ≤ u.V := by
  obtain ⟨x,hx⟩ := u.live
  have h : 1 ≤ u.marks.failures.card + u.marks.selected.card := by
    rcases u.marks.in_active.mp hx with k|⟨y,m,_⟩
    · have := card_pos.mpr ⟨_,k⟩; omega
    · have := card_pos.mpr ⟨_,m⟩; omega
  have t : 1 ≤ (u.marks.failures.card:ℝ) + u.marks.selected.card := by exact_mod_cast h
  exact ⟨t.trans u.marks.cardinal.1,t.trans u.marks.cardinal.2⟩

theorem count (h : 1 ≤ β) :
    u.X ≤ 80*(Z+1)*(g.levels β)*(u.W+u.I) ∧
    u.k ≤ (Z+1)*(u.W+u.I) ∧ (j:ℝ)+1 ≤ 8*(u.W+u.I) := by
  have a := g.geometry_bound h u.buffer u.grid u.live u.size
  have w : 0 ≤ u.W+u.I := add_nonneg u.marks.W_nonneg u.nn.2.2
  refine ⟨a.trans ?_,(g.k_bound u.buffer).trans ?_,g.horizon h u.live⟩
  · apply mul_le_mul_of_nonneg_right _ w
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (log_nonneg h)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right u.nn.2.2) (by positivity)

theorem taxes {C : ℝ} (c : 0 < C) (h : 1 ≤ β) :
    2*C*(1+β/(g.M β j)^2) + (2*C^2+4*C)*u.X + C*log (g.M β j) + u.k*log β ≤
      Geometry.factor C Z*(1+β/(g.M β j)^2) +
        Gain.overhead (Geometry.factor C Z) β g.B*(u.W+u.I) := by
  obtain ⟨x,k,hor⟩ := u.count h
  exact g.overhead_bound c h (u.positive.1.trans (le_add_of_nonneg_right u.nn.2.2)) hor x k

end Layout
end SunHu.Defect
