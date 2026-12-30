import Orient.Swap.End.Pieces
import Orient.Swap.Loc.Representative

/-! The radial coordinate in the fitted frame differs from the label
radius times the spacing by at most twice the displacement allowance. -/
noncomputable section
open LJ Set Filter Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap.End

def rho (θ : ℝ) (z x : Plane) :=
  max |projection θ true (x-z)| |projection θ false (x-z)|

lemma rho_le (θ : ℝ) (z x y : Plane) : rho θ z x ≤ rho θ z y + 2*‖x-y‖ := by
  have h (i) : |projection θ i (x-z)| ≤ |projection θ i (y-z)| + 2*‖x-y‖ := by
    have e := projection_le θ i (x-y)
    rw [← sub_sub_sub_cancel_right x y z,map_sub,sub_sub_sub_cancel_right] at e
    exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub ..).trans e)
  rw [rho,rho,← max_add_add_right]
  exact max_le_max (h _) (h _)

lemma rho_motion {l : ℝ} (hl : 0 < l) (R : ℕ) (p : Period) (ν : Channel) (w : Lattice) :
    rho (angle R p ν) (centre R p ν) (motion R l p ν w) = l*rad w := by
  have e : 0 < Real.sqrt 3 := by positivity
  have t (i) : projection (angle R p ν) i (motion R l p ν w-centre R p ν) =
      l*latticeCoord i w := by
    cases i <;> simp [projection,latticeCoord,motion,triPoint] <;> field_simp
    ring
  simp only [rho,t,abs_mul,abs_of_pos hl,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,
    rad,Nat.cast_max,mul_max_of_nonneg _ _ hl.le]
  rfl

lemma rho_convex (θ : ℝ) (z : Plane) (r : ℝ) : Convex ℝ {x | rho θ z x ≤ r} := by
  simp only [rho,max_le_iff,ofPred_and]
  exact (strip_convex _ _ _).inter (strip_convex _ _ _)

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel} {e : Seam}
  {w : Lattice} {x : Plane}

structure Context (a : Params) (U : Correction) (j : ℕ) (p q : Period) (ν : Channel) : Prop
    extends BandSize a j ((run a U).spacing j) where
  num : Numeric a
  valid : a.Valid
  cold : a.Cold
  test : TestScale a
  scale : LocalScale a
  spaced : (run a U).Spaced j
  hp : a.radius j ≤ p.L
  ref : (run a U).reference j q
  angle_eq : q.angle = (run a U).fitAngle j p ν
  positive : 0 < (run a U).Zo j p ν
  gap : 4*a.η ≤ (run a U).spacing j
  avail : Available a

def length (r : Run) (j : ℕ) := r.spacing j*r.a.R j
def width (a : Params) (j : ℕ) := a.η*a.R j/10
def coord (a : Params) (j : ℕ) (p : Period) (ν : Channel) :=
  rho (angle (a.R j) p ν) (centre (a.R j) p ν)

namespace Context
variable (c : Context a U j p q ν)
include c

lemma Rpos : 0 < a.R j := by have := c.big; omega
lemma hr : 1000 ≤ (a.R j:ℝ) := by exact_mod_cast c.big
lemma η : 0 < a.η := c.valid.2.2.1
lemma lp : 0 < length (run a U) j := mul_pos c.pos (Nat.cast_pos.mpr c.Rpos)
lemma unit : (run a U).spacing j ≤ length (run a U) j / 1000 := c.toBandSize.unit
lemma bounds : a.η ≤ width a j ∧ width a j ≤ length (run a U) j / 40 := by
  change _ ∧ _ ≤ (run a U).spacing j * a.R j / 40
  unfold width
  constructor <;> linarith [mul_le_mul_of_nonneg_right c.gap (Nat.cast_nonneg (α := ℝ) (a.R j)),
    mul_le_mul_of_nonneg_left c.hr c.η.le,c.η]
lemma long (e : Seam) : 100*length (run a U) j ≤ (seamPeriod p q e).L :=
  period_long c.scale c.toBandSize c.hp c.ref e
lemma usable (e : Seam) : a.minL j ≤ (seamPeriod p q e).L := by
  rw [seamPeriod]
  split
  · rw [show q.L = a.M j*(run a U).spacing j from c.ref]
    have h := c.avail j _ (c.spaced.1 j le_rfl).1
    cases j with
    | zero => exact h.1
    | succ i => exact h.2 i (Nat.lt_succ_self i)
  exact (period_bounds c.num c.scale c.hp).2.2.2.2

lemma position (he : e ∈ (run a U).seams j p ν)
    (hw : w ∈ supplied (a.R j) e.oldCore e.periodic) :
    let Y := seamField (run a U) j p ν e
    let l := (run a U).spacing j
    |coord a j p ν (Y w) - l*rad w| ≤ length (run a U) j/500 := by
  intro Y l
  let T := motion (a.R j) l p ν w
  let f := coord a j p ν
  have eq : l*rad w = f T := (rho_motion c.pos ..).symm
  have h : ‖Y w-T‖ ≤ length (run a U) j/1000 := seam_near c.toBandSize c.cold he hw
  have h₁ : f (Y w) ≤ f T + 2*‖Y w-T‖ := rho_le .. 
  have h₂ : f T ≤ f (Y w) + 2*‖T-Y w‖ := rho_le ..
  rw [norm_sub_rev] at h₂
  rw [eq]
  exact abs_le.mpr ⟨by change _ ≤ f _ - _; linarith,by change f _ - _ ≤ _; linarith⟩

lemma low (he : e ∈ (run a U).seams j p ν)
    (hw : w ∈ supplied (a.R j) e.oldCore e.periodic) {t : ℝ} (h : t*a.R j ≤ rad w) :
    (t-0.002)*length (run a U) j ≤ coord a j p ν (seamField (run a U) j p ν e w) := by
  have b := (abs_le.mp (c.position he hw)).1
  simp only [length,show (run a U).a = a from rfl] at b ⊢
  linarith [mul_le_mul_of_nonneg_left h c.pos.le]

lemma high (he : e ∈ (run a U).seams j p ν)
    (hw : w ∈ supplied (a.R j) e.oldCore e.periodic) {t : ℝ} (h : (rad w:ℝ) ≤ t*a.R j) :
    coord a j p ν (seamField (run a U) j p ν e w) ≤ (t+0.002)*length (run a U) j := by
  have b := (abs_le.mp (c.position he hw)).2
  simp only [length,show (run a U).a = a from rfl] at b ⊢
  linarith [mul_le_mul_of_nonneg_left h c.pos.le]

lemma near_centre (he : e ∈ (run a U).seams j p ν)
    (hw : w ∈ supplied (a.R j) e.oldCore e.periodic) (h : rad w ≤ 5*a.R j) :
    ‖seamField (run a U) j p ν e w - centre (a.R j) p ν‖ ≤ 9*length (run a U) j :=
  (motion_upper c.toBandSize (seam_near c.toBandSize c.cold he hw)
    (by exact_mod_cast h : (rad w:ℝ) ≤ 5*a.R j)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) c.lp.le)

lemma core (he : e ∈ (run a U).seams j p ν)
    (hx : x ∈ e.core.image Prod.fst) :
    ‖x-centre (a.R j) p ν‖ ≤ 9*length (run a U) j ∧
    coord a j p ν x ≤ (1+0.002)*length (run a U) j := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have g := he.1.2.2.1 _ hy
  have h := c.Rpos
  constructor
  · refine inside_radius h g fun v hv => c.near_centre he ?_ ?_ <;>
      have := boundary_iff.mp hv
    · exact in_supplied (by omega) (by omega)
    omega
  refine inside_convex h g (rho_convex _ _ _) fun v hv => ?_
  have e := boundary_iff.mp hv
  exact c.high he (in_supplied (by omega) (by omega)) (by rw [e,one_mul])

lemma far_shift (e : Seam) {x y : Plane}
    (hx : ‖x-centre (a.R j) p ν‖ ≤ 9*length (run a U) j)
    (hy : ‖y-centre (a.R j) p ν‖ ≤ 88*length (run a U) j)
    (gap : coord a j p ν x + 2*width a j ≤ coord a j p ν y) (v : Lattice) :
    width a j ≤ ‖y+(seamPeriod p q e).shift v-x‖ := by
  by_cases hv : v = 0
  · rw [hv,shift_zero,add_zero]
    have h : coord a j p ν y ≤ coord a j p ν x + 2*‖y-x‖ := rho_le ..
    linarith
  have t := norm_sub_le (y+(seamPeriod p q e).shift v-x) (y-x)
  rw [sub_sub_sub_cancel_right,add_sub_cancel_left] at t
  rw [norm_sub_rev] at hx
  linarith [shift_large (seamPeriod p q e) hv,c.long e,c.bounds.2,c.lp,
    norm_sub_le_norm_sub_add_norm_sub y (centre (a.R j) p ν) x]

end Context
end Orient.Swap.End
