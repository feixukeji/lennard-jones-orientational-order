import Order.PhiLine
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
open LJ Set
namespace Orient.Vib.Mod
open Concrete

private lemma unshift_deriv {f : ℝ → ℝ} {x d : ℝ}
    (h : HasDerivAt (fun t => f (x+t)) d 0) : HasDerivAt f d x := by
  have h' : HasDerivAt (fun t => f (x+t)) d (x-x) := by rwa [sub_self]
  simpa only [← add_sub_assoc,add_sub_cancel_left] using h'.comp_sub_const x x

lemma unshift_line {f : ℝ → ℝ} {x d e : ℝ} (h : Line (fun t => f (x+t)) d e) :
    HasDerivAt f d x ∧ HasDerivAt (deriv f) e x := by
  have h₂ := h.second
  rw [show deriv (fun t => f (x+t)) = (fun t => deriv f (x+t)) from
    funext (deriv_comp_const_add f x)] at h₂
  exact ⟨unshift_deriv h.first,unshift_deriv h₂⟩

-- The derivative series is summable at x, so we can apply this estimate again.
lemma geometric_deriv {η q M x : ℝ} (F : ℕ → ℝ → ℝ)
    (hq : 0 ≤ q) (hq' : q < 1)
    (diff : ∀ k y, η < y → HasDerivAt (F k) (deriv (F k) y) y)
    (bound : ∀ k y, η < y → ‖deriv (F k) y‖ ≤ M*q^k)
    (hx : η < x) (sum : Summable fun k => F k x) :
    HasDerivAt (fun y => ∑' k, F k y) (∑' k, deriv (F k) x) x ∧
    (Summable fun k => deriv (F k) x) ∧ |∑' k, deriv (F k) x| ≤ M*(1-q)⁻¹ := by
  have major := (summable_geometric_of_lt_one hq hq').mul_left M
  have s : Summable fun k => deriv (F k) x :=
    Summable.of_norm_bounded major fun k => bound k x hx
  refine ⟨hasDerivAt_tsum_of_isPreconnected (g := F) (g' := fun k => deriv (F k))
    (t := Ioi η) major isOpen_Ioi isPreconnected_Ioi diff bound hx sum hx,s,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm s.norm).trans
    ((s.norm.tsum_le_tsum (fun k => bound k x hx) major).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq']

theorem site_derivatives {η B : ℝ} (he : 0 < η) (hb : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a : Params} {L δ : ℝ} {U : Correction}, listRadius a = B →
      Regular η L U → PlaneNorm η U δ → 0 ≤ δ → ∀ x : ℝ, η < x →
      let f := site a U
      HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (deriv (deriv f) x) x ∧
      |f x| + |deriv f x| + |deriv (deriv f) x| ≤ C*δ := by
  obtain ⟨K,_,line⟩ := phi_line he hb
  let C := siteCost B*(16/15) + K*B*(1-1/8)⁻¹ + K*B^2*(1-1/4)⁻¹
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro a L δ U hB reg norm hd x hx f
  let F (k : ℕ) (y : ℝ) := terms a U y k
  have ha : 0 ≤ listRadius a := hB.symm ▸ hb
  have estimates (k : ℕ) (y : ℝ) (hy : η < y) :
      HasDerivAt (F k) (deriv (F k) y) y ∧
      HasDerivAt (deriv (F k)) (deriv (deriv (F k)) y) y ∧
      ‖deriv (F k) y‖ ≤ K*B*δ*(1/8:ℝ)^k ∧
      ‖deriv (deriv (F k)) y‖ ≤ K*B^2*δ*(1/4:ℝ)^k := by
    obtain ⟨d,e,jet,_,bd,be⟩ := line reg norm hd k (triPoint y) (triPoint 1) (B*2^k)
      (triPoint_zero _) (triPoint_zero _) (tri_apart hy _) (by positivity)
      (fun i hi => ((offsets_iff i _).mp hi).2)
    have shifted : Line (fun t => F k (y+t)) d e := by
      refine jet.congr (.of_forall fun t => ?_)
      have tr : triPoint (y+t) = (triPoint y + t • triPoint 1 : Patch) := by
        funext i
        rw [Pi.add_apply,Pi.smul_apply,Local.triPoint_smul (y+t),add_smul,Local.triPoint_smul y]
      simp only [F,terms,hB,tr]
    obtain ⟨d₁,d₂⟩ := unshift_line (f := F k) (x := y) shifted
    refine ⟨d₁.differentiableAt.hasDerivAt,d₂.differentiableAt.hasDerivAt,?_,?_⟩
    · rw [Real.norm_eq_abs,d₁.deriv]
      refine bd.trans_eq ?_
      rw [show (1/8:ℝ) = 1/16*2 by norm_num,mul_pow]
      ring
    rw [Real.norm_eq_abs,d₂.deriv]
    refine be.trans_eq ?_
    rw [mul_pow,pow_right_comm (2:ℝ) k 2,show (1/4:ℝ) = 1/16*2^2 by norm_num,
      mul_pow (1/16:ℝ)]
    ring
  have first (y : ℝ) (hy : η < y) :=
    geometric_deriv (M := K*B*δ) F (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
      (fun k t ht => (estimates k t ht).1) (fun k t ht => (estimates k t ht).2.2.1)
      hy (terms_sum ha norm hd hy).1
  obtain ⟨d₁,s,b₁⟩ := first x hx
  obtain ⟨d₂,_,b₂⟩ := geometric_deriv (M := K*B^2*δ) (fun k => deriv (F k))
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (fun k t ht => (estimates k t ht).2.1)
    (fun k t ht => (estimates k t ht).2.2.2) hx s
  have df : HasDerivAt f (∑' k, deriv (F k) x) x := d₁
  have ddf : HasDerivAt (deriv f) (∑' k, deriv (deriv (F k)) x) x :=
    d₂.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx)
      fun y hy => (first y hy).1.deriv)
  refine ⟨df.differentiableAt.hasDerivAt,ddf.differentiableAt.hasDerivAt,?_⟩
  have b₀ := (terms_sum ha norm hd hx).2
  rw [hB] at b₀
  rw [ddf.deriv,df.deriv]
  refine (add_le_add (add_le_add b₀ b₁) b₂).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 C) hd)
  unfold C
  exact le_of_eq (by ring)

end Orient.Vib.Mod
