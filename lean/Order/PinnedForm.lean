import Order.PinnedWork
import Order.PinnedPaths
import Order.SpringContinuity

noncomputable section
open LJ LJ.Exp Real Finset Filter
namespace Orient.Vib.Pinned
open Concrete

variable {ι : Type} [Fintype ι] {N : ℕ} {Z X : ι → Patch} {l s : ℝ}

def Aligned (N : ℕ) (l δ : ℝ) (Z : ι → Patch) :=
  ∀ i v, hex v ≤ N → ‖Z i v - triPoint l v‖ ≤ δ

def radius (s : ℝ) := 2*⌈2*s⌉₊

def pairLine (a : Params) (Z X U : ι → Patch) (s t : ℝ) :=
  (∑ v ∈ offsets s, ∑ i, pair a (edge Z v i) (edge U v i + t • edge X v i))/2

theorem Consistent.wave_bounds (w : Window) (h : Consistent N Z X) (size : radius s ≤ N)
    (hs : 1 ≤ s) (hl : 0 < l) (hi : l ≤ 1) :
    let F := modeSum w.m w.n l s (orbit (grad X)) (polar X)
    factor w.m w.n l/200 * nearest X ≤ F ∧
      F ≤ 2*(factor w.m w.n l*(w.m+2)/(w.m-w.n))*nearest X := by
  exact mode_bound w.hn w.hm hl hi hs (orbit_nn _)
    (fun v hr m => h.polar_bounds v (covered_hex size m) hr)
    (fun k hk j hj => h.path k j ((Nat.le_of_lt_succ hk).trans size) hj)

theorem aligned_budget (w : Window) {ε : ℝ} (he : 0 < ε) (hs : 1 ≤ s) :
    ∃ δ > 0, ∀ {ι : Type} [Fintype ι] {N : ℕ} {Z X : ι → Patch} {l : ℝ},
      Consistent N Z X → radius s ≤ N → l ∈ FinVol.interval w → Aligned N l δ Z →
      |elastic Z X w.m w.n s - modeSum w.m w.n l s (orbit (grad X)) (polar X)| ≤
        2*ε*nearest X := by
  let a := ell w.m w.n (right w+1)
  have ht : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
  have low : 0 < a := ell_pos (hn w) w.hm (by linarith)
  have pos := zero_lt_one.trans_le hs
  obtain ⟨t,ht,close⟩ := spring_continuity w (R := s) low (by positivity : 0 < ε/s^8)
  refine ⟨t/2,half_pos ht,?_⟩
  intro ι _ N Z X l h size mem near
  have side : a ≤ l := mem.1.le
  have upper := mem.2.le.trans ((Exp.ell_le (hn w) w.hm le_rfl).trans
    (spacing_le_one (hn w) w.hm))
  have lp := low.trans_le side
  refine le_trans (h.mode_error (ε := ε) lp size ?_)
    ((mul_le_mul_of_nonneg_left (h.kernel hs size) he.le).trans_eq (by ring))
  intro i v u mv mu hr a' q
  have nz : u-v ≠ 0 := by
    intro e
    rw [e,pt,triPoint_zero,norm_zero] at hr
    exact lt_irrefl _ hr
  have high : ‖triPoint l (u-v)‖ ≤ s := by
    rw [pt_scale,norm_smul,Real.norm_of_nonneg lp.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) upper).trans a'
  have diff : ‖Z i u-Z i v-triPoint l (u-v)‖ ≤ t := by
    rw [← triPoint_sub,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith only [near i u mu,near i v mv])
  exact (close _ (side.trans (Mod.tri_le nz _)) high _ diff q).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left he.le (by positivity)
      (pow_le_pow_left₀ hr.le a' 8)) (sq_nonneg _))

end Orient.Vib.Pinned
