import Order.SeamOutput
import Orient.Swap.Loc.Embedding

/-! Geometry of a prescribed disc. The overlap with the old chart starts at
9R/2, so even an edge crossing the cut at 5R is an old edge. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Swap.Str.Prescribed
open Concrete

variable {a : Params} {j : ℕ} {l : ℕ → ℝ} {p : Period} {ν : Channel} {B : Cloud}
  {F Y Z : Patch} {v w : Lattice}

lemma disc_mem {R : ℕ} : v ∈ supplied R false false ↔ rad v < 5*R := by
  simp only [supplied,Finset.mem_filter,Concrete.square,Finset.mem_product,Finset.mem_Ico,
    Bool.false_eq_true,false_or,true_or,true_and,rad]
  omega

structure Joined (a : Params) (j : ℕ) (l : ℕ → ℝ) (p : Period) (ν : Channel)
    (B : Cloud) (F Y : Patch) : Prop where
  src : Source a j l p ν B F
  fixed : ∀ v, 9*a.R j ≤ 2*rad v → Y v = F v
  near : ∀ v, rad v ≤ 6*a.R j → ‖Y v-fitted a j l p ν v‖ ≤ smallDisp (a.R j) (l j)
  edges : EdgeControl a j l p ν Y

lemma splice (src : Source a j l p ν B F) (cold : a.Cold)
    (fit : fitField a j (l j) false false Z)
    (outer : ∀ v, 9*a.R j ≤ 2*rad v → rad v < 5*a.R j → physical a j (l j) p ν Z v = F v) :
    ∃ Y, Joined a j l p ν B F Y ∧ ∀ v, rad v < 5*a.R j → Y v = physical a j (l j) p ν Z v := by
  let Y := fun v => if rad v < 5*a.R j then physical a j (l j) p ν Z v else F v
  have inner (v) (hv : rad v < 5*a.R j) : Y v = physical a j (l j) p ν Z v := ite_eq_left hv
  have fixed (v) (hv : 9*a.R j ≤ 2*rad v) : Y v = F v := by
    by_cases b : rad v < 5*a.R j
    · exact (inner _ b).trans (outer _ hv b)
    exact ite_eq_right b
  have b := Real.sqrt_pos.mpr cold.1
  have big := src.size.big
  refine ⟨Y,⟨src,fixed,?_,?_⟩,inner⟩
  · intro v hv
    by_cases m : rad v < 5*a.R j
    · have u : ‖Z v‖ ≤ a.C*Real.sqrt a.β*root8 (a.R j) := fit.2.1 v (disc_mem.mpr m)
      rw [inner v m,physical,fitted,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity),
        LinearIsometryEquiv.norm_map,inv_mul_le_iff₀ b]
      exact u.trans ((by ring : a.C*Real.sqrt a.β*root8 (a.R j) =
        Real.sqrt a.β*(a.C*root8 (a.R j))).le.trans (mul_le_mul_of_nonneg_left src.size.small b.le))
    rw [fixed v (by omega)]
    refine (src.close (v := v) (in_patch (by omega) (by omega))).trans ?_
    unfold smallDisp
    linarith [src.tiny,src.root]
  intro v hv i hw
  change ‖(Y (v+eu i)-fitted a j l p ν (v+eu i))-(Y v-fitted a j l p ν v)‖ ≤ _
  by_cases m : rad v < 5*a.R j ∧ rad (v+eu i) < 5*a.R j
  · have step := fit.2.2 _ (disc_mem.mpr m.1) _ (disc_mem.mpr m.2) 0 (by
      rw [smul_zero,add_zero,add_sub_cancel_left]
      exact Rigid.hex_one.mpr ⟨i,rfl⟩)
    rw [inner _ m.2,inner _ m.1,physical,physical,fitted,add_sub_cancel_left,add_sub_cancel_left,
      ← smul_sub,← map_sub,norm_smul,LinearIsometryEquiv.norm_map,
      Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ b,norm_sub_rev]
    exact step.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) b.le)
  have := spoke_rad v i
  rw [fixed _ (by omega),fixed _ (by omega)]
  exact (src.old_edge (by omega) hv i).trans (by linarith [mul_pos src.size.pos src.size.τ.τ.1])

namespace Joined
variable (h : Joined a j l p ν B F Y)
include h

lemma field_edge (hv : rad v ≤ 6*a.R j) (i : Fin 6) (hw : rad (v+eu i) ≤ 6*a.R j) :
    ‖Y (v+eu i)-Y v-basis (l j) (angle (a.R j) p ν) i‖ ≤ l j*a.τ/1000 := by
  have e : fitted a j l p ν (v+eu i)-fitted a j l p ν v =
      basis (l j) (angle (a.R j) p ν) i := by
    simp only [fitted,motion,triPoint_add,map_add,add_sub_add_left_eq_sub,add_sub_cancel_left,basis]
  rw [← e,sub_sub_sub_comm]
  exact h.edges _ hv i hw

lemma edge_length (hv : rad v ≤ 6*a.R j) (i : Fin 6) (hw : rad (v+eu i) ≤ 6*a.R j) :
    ‖Y (v+eu i)-Y v‖ ∈ Icc (0.99*l j) (1.01*l j) := by
  have p := h.src.size.pos
  have b := (abs_norm_sub_norm_le _ _).trans (h.field_edge hv i hw)
  rw [basis_norm p] at b
  have t := mul_le_of_le_one_right p.le h.src.size.τ.τ.2
  constructor <;> linarith [abs_le.mp b]

lemma field_close (hv : rad v ≤ 5*a.R j+a.R j/2+1) (hw : rad w ≤ 6*a.R j)
    (near : ‖Y w-Y v‖ < 1.4*l j) : hex (w-v) ≤ 1 := by
  let T := fitted a j l p ν
  let d := fun u => Y (v+u)-T (v+u)
  have hl := h.src.size.pos
  have hR := h.src.size.big
  have lo : 0.85*l j*hex (w-v) ≤ ‖T w-T v‖ := by
    unfold T fitted
    rw [motion_dist]
    exact hex_lower hl _
  have size : 100*hex (w-v) ≤ a.R j := by
    have e₁ : ‖Y v-T v‖ ≤ smallDisp (a.R j) (l j) := h.near _ (by omega)
    have e₂ : ‖Y w-T w‖ ≤ smallDisp (a.R j) (l j) := h.near _ hw
    have t := h.src.size.toBandSize.unit
    unfold smallDisp at t e₁ e₂
    rw [norm_sub_rev] at e₂
    have b : l j*(100*hex (w-v)) ≤ l j*a.R j := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (T w) (Y w) (T v),
        norm_sub_le_norm_sub_add_norm_sub (Y w) (Y v) (T v)]
    exact_mod_cast (le_of_mul_le_mul_left b hl)
  have inc (u) (hu : hex u ≤ hex (w-v)) : rad (v+u) ≤ 6*a.R j := by
    have g := (le_max_left (rad u) _).trans hu
    simp only [rad,Prod.fst_add,Prod.snd_add] at g hv ⊢
    omega
  have lip := path_lip (D := d) (R := hex (w-v)) (by positivity : 0 ≤ l j/1000) le_rfl
    (fun u hu i hi => by
      have b := h.edges _ (inc u hu) i (by rw [add_assoc]; exact inc _ hi)
      unfold d
      rw [← add_assoc]
      exact b.trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hl.le h.src.size.τ.τ.2) (by norm_num)))
  unfold d at lip
  rw [add_sub_cancel,add_zero,sub_sub_sub_comm,norm_sub_rev] at lip
  by_contra! bad
  have e : (2:ℝ) ≤ hex (w-v) := by exact_mod_cast (by omega : 2 ≤ hex (w-v))
  linarith [mul_le_mul_of_nonneg_left e hl.le,
    (abs_le.mp (abs_norm_sub_norm_le (T w-T v) (Y w-Y v))).2]

lemma field_sep (hv : rad v ≤ 5*a.R j+a.R j/2+1) (hw : rad w ≤ 6*a.R j) (ne : w ≠ v) :
    0.99*l j ≤ ‖Y w-Y v‖ := by
  have hl := h.src.size.pos
  have r := h.src.size.big
  by_contra! short
  have u := h.field_close hv hw (by linarith)
  have e : hex (w-v) = 1 := by
    by_contra bad
    apply ne
    simp [hex,rad] at bad u
    simp [Prod.ext_iff]; omega
  obtain ⟨i,hi⟩ := Rigid.hex_one.mp e
  rw [sub_eq_iff_eq_add'.mp hi] at short hw
  exact short.not_ge (h.edge_length (by omega) i hw).1

lemma field_inj : InjOn Y ↑(extend (patch (a.R j) false)) := by
  intro w hw v hv eq
  by_contra ne
  have b := ext_new hw
  have r := h.src.size.big
  have t := h.field_sep (ext_new hv) (by omega) ne
  rw [eq,sub_self,norm_zero] at t
  linarith [h.src.size.pos]

lemma filled_inside (hi : rad v < 5*a.R j) : inside (5*a.R j) F (Y v) := by
  have hr := h.src.size.big
  generalize d : 9*a.R j - 2*rad v = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases lo : 9*a.R j ≤ 2*rad v
    · have hv : v ∈ patch (a.R j) true := in_patch (by omega) (by omega)
      obtain ⟨x,_,e,mem,_⟩ := h.src.good.2.2.2.2.2.2.1 v (in_extended hv)
      rw [h.fixed v lo,← e]
      exact inside_congr (by omega) (fun _ hw => (h.src.fixed_boundary hw).symm)
        (h.src.good.2.2.2.1 _ (mem.mpr hi)).2
    obtain ⟨i,e⟩ := outward v
    have m : 9*a.R j - 2*rad (v+eu i) < n := by omega
    have a := ih _ m (v := v+eu i) (by omega) rfl
    have step := (h.edge_length (v := v) (by omega) i (by omega)).2
    refine inside_move (by omega) a fun w hw => ?_
    exact lt_of_le_of_lt (add_le_add_right (step.trans (by linarith [h.src.size.pos])) _)
      (deep_clear h.src.size.toBandSize (v := v+eu i) (by omega)
        (h.near _ (by omega)) h.src.boundary_near w hw)

lemma exterior_label (hv : v ∈ patch (a.R j) false) {x : Plane × Bits} (hx : x ∈ ν.2.1)
    {d : Lattice} (near : ‖x.1+p.shift d-Y v‖ < 1.4*l j) :
    ∃ w, 5*a.R j ≤ rad w ∧ rad w ≤ 6*a.R j ∧ Y w = x.1+p.shift d := by
  have hr := h.src.size.big
  have lo : 9*a.R j ≤ 2*rad v := by
    by_contra! low
    have lp := h.src.size.pos
    have le := h.src.long_center (v := v) (by omega) (h.near _ (by omega))
    have e := centered (p := p) (x := x.1) (z := ν.1) d (by
      linarith [norm_sub_le_norm_sub_add_norm_sub (x.1+p.shift d) (Y v) ν.1])
    obtain ⟨dom,out⟩ := h.src.good.2.2.2.2.1 _ hx
    apply out
    refine ⟨dom,?_⟩
    rw [e]
    refine inside_congr (by omega) (fun _ g => h.src.fixed_boundary g)
      (inside_move (by omega) (h.filled_inside (v := v) (by omega)) ?_)
    intro w hw
    rw [norm_sub_rev (Y v)]
    exact lt_trans (add_lt_add_right near _) (deep_clear h.src.size.toBandSize (v := v)
      (by omega) (h.near _ (by omega)) h.src.boundary_near w hw)
  have eq : fillPatch (a.R j) (fitted a j l p ν) F v = Y v := by
    rw [h.fixed v lo,fillPatch,taper_one h.src.rp (by omega),one_smul]
    abel
  obtain ⟨w,low,high,e⟩ := h.src.exterior_label h.src.self_perturbed hv hx (d := d) (by rwa [eq])
  exact ⟨w,low,high,(h.fixed _ (by omega)).trans ((h.src.self_perturbed.1 w low).symm.trans e)⟩

end Joined
end Orient.Swap.Str.Prescribed
