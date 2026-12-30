import Order.SeamOutput
import Order.PathSmall
import Order.ExchangeMotionInputs
import Order.ExchangeMotionGeometry

noncomputable section
open LJ LJ.Local Filter Real
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

namespace ExchangeMotion

variable {a : Params} {j n : ℕ} {l : ℝ} {o t o' t' : Bool} {X Y : Patch}

private lemma convex_bound {u v : Plane} {K : ℝ} (s : ℝ) (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ K) :
    ‖part s • u + (1-part s) • v‖ ≤ K := by
  have h : |sigma s| ≤ 1 := by
    rw [sigma,abs_mul,abs_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (theta_le _)).trans (theta_le _)
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have p : 0 ≤ part s := by unfold part; linarith
  have q : 0 ≤ 1-part s := by unfold part; linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg p,Real.norm_of_nonneg q]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu p)
    (mul_le_mul_of_nonneg_left hv q)).trans_eq (by ring)

private lemma blend_step {x y u v : Plane} {s t K : ℝ} (hx : ‖x-u‖ ≤ K) (hy : ‖y-v‖ ≤ K)
    (change : t ≠ s → ‖x-u‖ ≤ K/4 ∧ ‖y-v‖ ≤ K/4 ∧ |part t-part s| * ‖u-v‖ ≤ K/4) :
    ‖(part s • x + (1-part s) • y) - (part t • u + (1-part t) • v)‖ ≤ K := by
  rw [show (part s • x + (1-part s) • y) - (part t • u + (1-part t) • v) =
    (part s • (x-u) + (1-part s) • (y-v)) + (part t-part s) • (v-u) by module]
  by_cases h : t = s
  · rw [h,sub_self,zero_smul,add_zero]
    exact convex_bound s hx hy
  obtain ⟨dx,dy,cost⟩ := change h
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,norm_sub_rev v u]
  linarith only [convex_bound s dx dy,cost,norm_nonneg (x-u),hx]

private lemma ring_edge (sc : Bounds a j (n+1) l) (both : Bool)
    (hx : fitField a j l o t X) (hy : fitField a j l o' t' Y)
    (tx : tight a j (n+1) l X) (ty : tight a j (n+1) l Y)
    (v : Lattice) (i : Fin 6) (hv : v ∈ Ring (a.R j)) (hw : v+eu i ∈ Ring (a.R j)) :
    ‖exchange (a.R j) (n+1) both X Y v - exchange (a.R j) (n+1) both X Y (v+eu i)‖ ≤
      limit a l := by
  have unit : hex (eu i) = 1 := Rigid.hex_one.mpr ⟨i,rfl⟩
  have step : hex (v+eu i-v+(100*a.R j : ℕ) • (0:Lattice)) = 1 := by
    rw [smul_zero,add_zero,add_sub_cancel_left,unit]
  rw [mix_part,mix_part]
  refine blend_step (hx.2.2 _ (common_label hv) _ (common_label hw) 0 step)
    (hy.2.2 _ (common_label hv) _ (common_label hw) 0 step) ?_
  intro diff
  have width8 := sc.wide
  have short : hex (eu i) ≤ 4*1 := by omega
  have inside := (change_location (s := 1) (both := both) (v := v)
    (show 0 < width (a.R j) (n+1) by omega) width8 short diff).2.2
  have mv : v ∈ region (a.R j) (n+1) := by simpa using inside 0 (by simp [hex,rad])
  have mw := inside (eu i) short
  refine ⟨tx v mv i mw,ty v mv i mw,?_⟩
  have pair : ‖X (v+eu i)-Y (v+eu i)‖ ≤ 2*size a j := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hx.2.1 _ (common_label hw))
      (hy.2.1 _ (common_label hw)))
  exact (mul_le_mul_of_nonneg_left pair (abs_nonneg _)).trans (sc.slow both v i)

private lemma fit (sc : Bounds a j (n+1) l) (both : Bool)
    (hx : fitField a j l o t X) (hy : fitField a j l o' t' Y)
    (tx : tight a j (n+1) l X) (ty : tight a j (n+1) l Y) :
    fitField a j l (if both then o else o') t (exchange (a.R j) (n+1) both X Y) := by
  have hw : 0 < width (a.R j) (n+1) := lt_of_lt_of_le (by decide) sc.wide
  have inner : fitField a j l (if both then o else o') (if both then t else t')
      (if both then X else Y) := by split <;> assumption
  have low {v} (h : rad v < 2*a.R j) :
      exchange (a.R j) (n+1) both X Y v = (if both then X else Y) v := by
    simpa only [Run.mask,ite_eq_left h] using congrFun (exchange_inside X Y hw both) v
  have high {v} (h : 9*a.R j ≤ 2*rad v) :
      exchange (a.R j) (n+1) both X Y v = X v := by
    simpa only [Run.mask,ite_eq_left h] using congrFun (exchange_outside X Y (a.R j) n both) v
  refine ⟨?_,?_,?_⟩
  · intro v hv
    by_cases lo : rad v < 2*a.R j
    · rw [low lo]
      exact inner.1 v (fun m => hv ((inner_labels lo).mp m))
    have hi : 9*a.R j ≤ 2*rad v := by
      by_contra bad
      exact hv (in_supplied (by omega) (by omega))
    rw [high hi]
    exact hx.1 v (fun m => hv ((outer_labels hi).mp m))
  · intro v hv
    by_cases lo : rad v < 2*a.R j
    · rw [low lo]
      exact inner.2.1 v ((inner_labels lo).mp hv)
    by_cases hi : 9*a.R j ≤ 2*rad v
    · rw [high hi]
      exact hx.2.1 v ((outer_labels hi).mp hv)
    have m : v ∈ Ring (a.R j) := annulus_mem.mpr (by omega)
    rw [mix_part]
    exact convex_bound _ (hx.2.1 _ (common_label m)) (hy.2.1 _ (common_label m))
  intro v hv w hw b step
  rcases edge_cases sc.big hv hw step with ⟨p,q⟩|⟨p,q⟩|⟨mv,mw,i,rfl⟩
  · rw [high p,high q]
    exact hx.2.2 _ ((outer_labels p).mp hv) _ ((outer_labels q).mp hw) b step
  · rw [low p,low q]
    exact inner.2.2 _ ((inner_labels p).mp hv) _ ((inner_labels q).mp hw) b step
  exact ring_edge sc both hx hy tx ty v i mv mw

end ExchangeMotion

theorem exchange_motion (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U j, (run a U).Spaced j →
    ∀ n, n+1 ≤ last a j → ∀ p ν (both : Bool) (x y : Seam),
      let r := run a U
      let R := a.R j
      oldStrip r j n p ν x → x.oldCore = true → x.periodic = both →
      y ∈ r.seams j p ν → y.oldCore = false → y.periodic = true →
      fitField a j (r.spacing j) both both (exchange R (n+1) both x.field y.field) ∧
      fitField a j (r.spacing j) (!both) true (exchange R (n+1) both y.field x.field) := by
  filter_upwards [ExchangeMotion.scales w] with a scales
  intro num valid cold U j sp n hn p ν both x y r R hx xo xt hy yo yt
  have sc := scales num valid U j sp (n+1) hn
  have fx := ExchangeMotion.input_fit hx.1
  have fy := ExchangeMotion.input_fit hy
  rw [xo,xt] at fx
  rw [yo,yt] at fy
  have tx := ExchangeMotion.old_tight sc hx
  have ty := ExchangeMotion.ideal_tight sc valid cold hy yo yt
  have first := ExchangeMotion.fit sc both fx fy tx ty
  have second := ExchangeMotion.fit sc both fy fx ty tx
  cases both <;> exact ⟨first,second⟩

end Orient.Swap.Str
