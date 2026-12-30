import Order.SiteDeriv
import Order.JointLists

noncomputable section
open LJ Real Set Filter Topology
namespace Orient.Vib.Mod
open Concrete

private lemma regular_series {p x : ℝ} (F : ℕ → ℝ → ℝ)
    (sm : ∀ k, ContDiffOn ℝ 2 (F k) (Ioi p))
    {u v : ℕ → ℝ} (su : Summable u) (sv : Summable v)
    (bound : ∀ k y, y ∈ Ioi p →
      ‖deriv (F k) y‖ ≤ u k ∧ ‖deriv (deriv (F k)) y‖ ≤ v k)
    (hx : p < x) (s : Summable fun k => F k x) :
    ContDiffAt ℝ 2 (fun y => ∑' k, F k y) x := by
  let G (k : ℕ) := deriv (F k)
  let f := fun y => ∑' k, F k y
  have sm₁ (k) : ContDiffOn ℝ 1 (G k) (Ioi p) :=
    (sm k).deriv_of_isOpen isOpen_Ioi (by norm_num)
  have first (y) (hy : y ∈ Ioi p) : HasDerivAt f (∑' k, G k y) y :=
    hasDerivAt_tsum_of_isPreconnected (g := F) (g' := G) (t := Ioi p) (y₀ := x)
      su isOpen_Ioi isPreconnected_Ioi
      (fun k t ht => ((sm k).contDiffAt (Ioi_mem_nhds ht)).differentiableAt
        (by norm_num) |>.hasDerivAt)
      (fun k t ht => (bound k t ht).1) hx s hy
  have s₁ : Summable fun k => G k x :=
    Summable.of_norm_bounded su fun k => (bound k x hx).1
  have second (y) (hy : y ∈ Ioi p) : HasDerivAt (deriv f) (∑' k, deriv (G k) y) y := by
    have d := hasDerivAt_tsum_of_isPreconnected (g := G) (g' := fun k => deriv (G k))
      (t := Ioi p) (y₀ := x) sv isOpen_Ioi isPreconnected_Ioi
      (fun k t ht => ((sm₁ k).contDiffAt (Ioi_mem_nhds ht)).differentiableAt
        one_ne_zero |>.hasDerivAt)
      (fun k t ht => (bound k t ht).2) hx s₁ hy
    exact d.congr_of_eventuallyEq (eventuallyEq_of_mem (Ioi_mem_nhds hy)
      fun t ht => (first t ht).deriv)
  have cont : ContinuousOn (fun y => ∑' k, deriv (G k) y) (Ioi p) :=
    continuousOn_tsum (f := fun k => deriv (G k))
      (fun k => (sm₁ k).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
      sv (fun k t ht => (bound k t ht).2)
  suffices ContDiffOn ℝ 2 f (Ioi p) from this.contDiffAt (Ioi_mem_nhds hx)
  refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
    ⟨fun y hy => (first y hy).differentiableAt.differentiableWithinAt,by simp,?_⟩
  exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
    ⟨fun y hy => (second y hy).differentiableAt.differentiableWithinAt,by simp,
      contDiffOn_zero.mpr (cont.congr fun y hy => (second y hy).deriv)⟩

theorem site_regular {a : Params} {U : Correction} {x L δ : ℝ} (m : Margin a x)
    (hr : 0 ≤ listRadius a) (reg : Regular a.η L U) (norm : PlaneNorm a.η U δ) (hd : 0 ≤ δ) :
    ContDiffAt ℝ 2 (site a U) x := by
  obtain ⟨K,_,line⟩ := phi_line m.eta hr
  let F (k : ℕ) (y : ℝ) := terms a U y k
  have mar (y) (hy : y ∈ Ioi (2*a.η)) : Margin a y :=
    ⟨m.eta,hy,m.beta,m.tol,m.small⟩
  have sm (k) : ContDiffOn ℝ 2 (F k) (Ioi (2*a.η)) :=
    fun y hy => (regular_term (mar y hy) reg k).contDiffWithinAt
  have s₁ := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num)).mul_left (K*listRadius a*δ)
  have s₂ := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_left (K*listRadius a^2*δ)
  refine regular_series F sm s₁ s₂ ?_ m.gap
    (terms_sum hr norm hd (by linarith [m.eta,m.gap] : a.η < x)).1
  intro k y hy
  obtain ⟨d,e,jet,_,bd,be⟩ := line reg norm hd k (triPoint y) (triPoint 1)
    (listRadius a*2^k) (triPoint_zero _) (triPoint_zero _) ((mar y hy).apart _)
    (by positivity) (fun i hi => ((offsets_iff i _).mp hi).2)
  have shifted : Line (fun t => F k (y+t)) d e := by
    refine jet.congr (.of_forall fun t => ?_)
    have tr : triPoint (y+t) = (triPoint y + t • triPoint 1 : Patch) := by
      funext i
      rw [Pi.add_apply,Pi.smul_apply,Local.triPoint_smul (y+t),add_smul,Local.triPoint_smul y]
    simp only [F,terms,tr]
  have shift : deriv (fun t => F k (y+t)) = fun t => deriv (F k) (y+t) :=
    funext (deriv_comp_const_add (F k) y)
  rw [← shifted.first.deriv,deriv_comp_const_add,add_zero] at bd
  rw [← shifted.second.deriv,shift,deriv_comp_const_add,add_zero] at be
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  constructor
  · refine bd.trans_eq ?_
    rw [show (1/8:ℝ) = 1/16*2 by norm_num,mul_pow]
    ring
  refine be.trans_eq ?_
  rw [mul_pow,pow_right_comm (2:ℝ) k 2,show (1/4:ℝ) = 1/16*2^2 by norm_num,
    mul_pow (1/16:ℝ)]
  ring

end Orient.Vib.Mod
