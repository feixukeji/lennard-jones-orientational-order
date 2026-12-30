import Order.SeamOutput
import Order.ShortRoute
import Order.AnnulusGate

/-! Geometric bounds before positivity of the periodic sewing is known.
They only use the size and edge constraints on the displacement. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
  {Z : Patch} {v w : Lattice}

def placed (r : Run) (j : ℕ) (p : Period) (ν : Channel) :=
  physical r.a j (r.spacing j) p ν

def bandCloud (r : Run) (j : ℕ) (p : Period) (ν : Channel) (Z : Patch) :=
  End.sites (placed r j p ν Z) (Ring (r.a.R j))

section
variable (c : End.Context a U j p q ν)
  (fit : fitField a j ((run a U).spacing j) true true Z)
include c fit

lemma placed_near (hv : v ∈ ringSet (a.R j)) :
    let l := (run a U).spacing j
    ‖placed (run a U) j p ν Z v-motion (a.R j) l p ν v‖ ≤ smallDisp (a.R j) l := by
  intro l
  have b := Real.sqrt_pos.mpr c.cold.1
  change ‖physical a j l p ν Z v - _‖ ≤ _
  rw [physical,add_sub_cancel_left,norm_smul,LinearIsometryEquiv.norm_map,
    Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ b]
  exact (fit.2.1 v hv).trans ((by unfold size root8; ring :
    size a j = √a.β*(a.C*root8 (a.R j))).le.trans (mul_le_mul_of_nonneg_left c.small b.le))

lemma placed_edge (hv : v ∈ Ring (a.R j)) (hw : w ∈ Ring (a.R j))
    (step : hex (w-v) = 1) :
    let r := run a U
    let T := motion (a.R j) (r.spacing j) p ν
    let D := placed r j p ν Z - T
    ‖D w-D v‖ ≤ r.spacing j*a.τ/1000 := by
  intro r T D
  have inc {u} (m : u ∈ Ring (a.R j)) : u ∈ ringSet (a.R j) :=
    in_supplied (annulus_mem.mp m).1 (annulus_mem.mp m).2
  have e := fit.2.2 v (inc hv) w (inc hw) 0 (by rwa [smul_zero,add_zero])
  have b := Real.sqrt_pos.mpr c.cold.1
  change ‖(physical a j (r.spacing j) p ν Z w - T w) -
    (physical a j (r.spacing j) p ν Z v - T v)‖ ≤ _
  unfold T
  rw [physical,physical,add_sub_cancel_left,add_sub_cancel_left,← smul_sub,← map_sub,
    norm_smul,LinearIsometryEquiv.norm_map,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ b,norm_sub_rev]
  exact e.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) b.le)

lemma placed_gap (hv : v ∈ Ring (a.R j)) (hw : w ∈ Ring (a.R j)) :
    let r := run a U
    let Y := placed r j p ν Z
    0.8*r.spacing j*hex (w-v) ≤ ‖Y w-Y v‖ := by
  intro r Y
  let l := r.spacing j
  let T := motion (a.R j) l p ν
  let D := Y-T
  have hl : 0 < l := c.pos
  have ht := c.test.τ
  have h (u) (m : u ∈ Ring (a.R j)) : ‖D u‖ ≤ l*a.R j/1000 :=
    placed_near c fit (in_supplied (annulus_mem.mp m).1 (annulus_mem.mp m).2)
  have b : (rad (w-v):ℝ) ≤ hex (w-v) := Nat.cast_le.mpr (le_max_left _ _)
  have lip : ‖D w-D v‖ ≤ 2*hex (w-v)*(l/1000) := by
    by_cases small : rad (w-v) ≤ a.R j
    · have edge (i) (mi : i ∈ Ring (a.R j)) (k) (mk : k ∈ Ring (a.R j)) (e : hex (k-i) = 1) :
          ‖D k-D i‖ ≤ l/1000 := (placed_edge c fit mi mk e).trans
        (div_le_div_of_nonneg_right (mul_le_of_le_one_right hl.le ht.2) (by norm_num))
      exact (short_route (by positivity) edge hv hw small).trans (by gcongr)
    have d := (Nat.cast_le.mpr (le_of_not_ge small)).trans b
    exact (norm_sub_le _ _).trans (by linarith only [h w hw,h v hv,mul_le_mul_of_nonneg_left d hl.le])
  have lower := hex_lower hl (w-v)
  rw [← motion_dist (a.R j) l p ν] at lower
  have tri := norm_sub_le (Y w-Y v) (D w-D v)
  rw [show Y w-Y v-(D w-D v) = T w-T v by simp only [D,Pi.sub_apply]; abel] at tri
  change 0.8*l*hex (w-v) ≤ _
  change 0.85*l*hex (w-v) ≤ ‖T w-T v‖ at lower
  linarith only [lower,tri,lip,mul_nonneg hl.le (Nat.cast_nonneg (α := ℝ) (hex (w-v)))]

theorem placed_separation (hv : v ∈ Ring (a.R j)) (hw : w ∈ Ring (a.R j)) (ne : w ≠ v) :
    let Y := placed (run a U) j p ν Z
    a.η < ‖Y w-Y v‖ := by
  have pos : 1 ≤ hex (w-v) := by
    by_contra! bad
    apply ne
    simp only [hex,rad,Prod.fst_sub,Prod.snd_sub] at bad
    apply Prod.ext <;> omega
  have t : (1:ℝ) ≤ hex (w-v) := by exact_mod_cast pos
  intro Y
  linarith only [placed_gap c fit hv hw,c.gap,c.η,mul_le_mul_of_nonneg_left t c.pos.le]

lemma placed_chart {k : ℕ} (d : a.c ∈ Set.Ioc (0:ℝ) (1/100)) (mid : midRoot (a.R j) v)
    (hk : k ≤ a.topBit j) :
    let r := run a U
    let Y := placed r j p ν Z
    FullPatch a (r.spacing (birth a k)) (2^k) ↑((bandCloud r j p ν Z).image Prod.fst)
      (Y v) (fun u => Y (v+u)) := by
  intro r Y
  have room : 16*2^(k+1) ≤ a.R j := by
    have : 2^k ≤ a.scale j := Nat.pow_le_pow_right (by decide) hk
    have := c.active
    rw [pow_succ]
    omega
  have inc {w} (hw : hex w ≤ 4*2^k+1) : v+w ∈ Ring (a.R j) := by
    refine annulus_mem.mpr (mid_inside mid room ?_)
    rw [pow_succ]
    have : 1 ≤ 2^k := one_le_pow₀ (by decide)
    omega
  have born : birth a k ≤ j := by
    unfold birth
    split
    · exact Nat.find_min' _ hk
    exact Nat.zero_le _
  refine ⟨by simp,?_,?_,?_⟩
  · intro w hw t ht eq
    apply add_left_cancel (a := v)
    by_contra ne
    exact norm_sub_pos_iff.mp (c.η.trans
      (placed_separation c fit (inc (ball_mem.mp ht)) (inc (ball_mem.mp hw)) ne)) eq
  · intro w hw
    exact mem_image.mpr ⟨(Y (v+w),∅),mem_image.mpr ⟨v+w,inc (ball_mem.mp hw),rfl⟩,rfl⟩
  intro w hw
  have hv := inc (hw.trans (Nat.le_succ _))
  refine star_perfect (θ := angle (a.R j) p ν) c.pos (spacing_range c.valid c.spaced born).1
    c.test.τ (frozen_drift d c.valid c.spaced born) ?_ ?_
      (by linarith only [c.test.τ.1]) (by linarith only [c.test.τ.1])
  · intro i
    have inc' := inc (hex_edge hw i)
    have e := placed_edge c fit hv inc' (by
      rw [← add_assoc,add_sub_cancel_left]
      exact Rigid.hex_one.mpr ⟨i,rfl⟩)
    dsimp only [Pi.sub_apply] at e
    rw [sub_sub_sub_comm,← add_assoc v w (eu i),motion,motion,
      add_sub_add_left_eq_sub,triPoint_add,map_add,add_sub_cancel_left] at e
    rw [← add_assoc]
    exact e
  intro z hz ne out
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
  have two : 2 ≤ hex (u-(v+w)) := by
    by_contra! bad
    rcases (Nat.le_of_lt_succ bad).lt_or_eq with t|t
    · have eq : u = v+w := by
        simp only [hex,rad,Prod.fst_sub,Prod.snd_sub] at t
        apply Prod.ext <;> omega
      exact ne (congrArg Y eq)
    obtain ⟨i,e⟩ := Rigid.hex_one.mp t
    exact out ⟨i,congrArg Y ((add_assoc v w (eu i)).symm.trans (sub_eq_iff_eq_add'.mp e).symm)⟩
  have le : (2:ℝ) ≤ hex (u-(v+w)) := by exact_mod_cast two
  change 1.4*r.spacing j ≤ ‖Y u-Y (v+w)‖
  linarith only [placed_gap c fit hv hu,mul_le_mul_of_nonneg_left le c.pos.le,c.pos]

end
end Orient.Swap.Str
