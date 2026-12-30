import Order.FittingSites
import Order.TrialAngle

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

private lemma fit_axes (l : ℝ) (k : ℕ) :
    triPoint l (k • (1,0)) = (k:ℝ) • !₂[l,0] ∧
    triPoint l (k • (0,1)) = (k:ℝ) • !₂[l/2,l*(√3/2)] := by
  constructor <;> apply plane_ext <;> simp [triPoint] <;> ring

theorem fit_matrix {a : Params} {i : ℕ} {p : Period} {z t : Plane} {θ l e : ℝ} {W : Patch}
    (hr : 64 ≤ a.R i) (he : 0 ≤ e)
    (close : ∀ u ∈ Concrete.band a i, ‖W u-z‖ ≤ p.L/4)
    (h : ∀ v ∈ fitDirs, ‖mean (fitBox (a.R i) v) (W-idealMotion t θ l)‖ ≤ e) :
    let ν := trial a i p W z
    ‖centre (a.R i) p ν-t‖ ≤ e ∧ frob (matrix (a.R i) p ν-basisFit l θ) ≤ 4*e/a.R i := by
  intro ν
  let F := Concrete.block (a.R i) p ν
  let m := ((21*a.R i/4 : ℕ) : ℝ)
  have size : (a.R i : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
  have pos : 0 < (a.R i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm := pos.trans_le size
  have err (v : Lattice) (hv : v ∈ fitDirs) :
      ‖F v - (t + rotP θ (triPoint l (fitSite (a.R i) v)))‖ ≤ e := by
    have eq := block_error (t := t) (θ := θ) (l := l) hr hv close
    exact (congrArg (fun u : Plane => ‖u‖) eq).trans_le (h v hv)
  have pair (v : Lattice) (q : Plane) (hp : v ∈ fitDirs) (hn : -v ∈ fitDirs)
      (site : triPoint l (fitSite (a.R i) v) = m • q) :
      ‖F v - (t + m • rotP θ q)‖ ≤ e ∧ ‖F (-v) - (t - m • rotP θ q)‖ ≤ e := by
    have neg : triPoint l (fitSite (a.R i) (-v)) = -(m • q) := by
      rw [← site,show fitSite (a.R i) (-v) = -fitSite (a.R i) v from smul_neg _ _]
      simpa only [triPoint_zero,zero_sub] using (triPoint_sub l 0 (fitSite (a.R i) v)).symm
    constructor
    · simpa only [site,map_smul] using err v hp
    simpa only [neg,map_neg,map_smul,sub_eq_add_neg] using err (-v) hn
  obtain ⟨sx,sy⟩ := fit_axes l (21*a.R i/4)
  obtain ⟨xp,xn⟩ := pair (1,0) _ (by decide) (by decide) sx
  obtain ⟨yp,yn⟩ := pair (0,1) _ (by decide) (by decide) sy
  constructor
  · change ‖(4:ℝ)⁻¹ • (F (1,0)+F (-(1,0))+F (0,1)+F (-(0,1)))-t‖ ≤ e
    refine le_of_eq_of_le ?_ (four_error xp xn yp yn)
    apply congrArg (fun u : Plane => ‖u‖)
    module
  have diff {u v q : Plane} (hu : ‖u-(t+m • q)‖ ≤ e) (hv : ‖v-(t-m • q)‖ ≤ e) :
      ‖u-v-(2*m) • q‖ ≤ 2*e := by
    rw [show u-v-(2*m) • q = (u-(t+m • q))-(v-(t-m • q)) by module,two_mul e]
    exact (norm_sub_le _ _).trans (add_le_add hu hv)
  have bound := columns_error hm (diff xp xn) (diff yp yn)
  rw [fit_columns l θ hm] at bound
  exact bound.trans (div_le_div_of_nonneg_left (by positivity) pos size)

end Orient.Rec
