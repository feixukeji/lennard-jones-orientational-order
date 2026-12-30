import Orient.Rec.Fibre.Spokes

noncomputable section
open LJ LJ.Local Set Filter
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete

variable {ℓ l q τ : ℝ}

structure Frozen (ℓ l q τ : ℝ) : Prop where
  pos : 0 < ℓ
  tau : 0 < τ
  small : τ ≤ 1/1000
  lo : 0 < q
  hi : q ≤ τ/2
  drift : |l/ℓ-1| ≤ τ/100

namespace Frozen
variable (h : Frozen ℓ l q τ)
include h

lemma bounds : 0.999*ℓ ≤ l ∧ l ≤ 1.001*ℓ := by
  obtain ⟨a,b⟩ := abs_le.mp h.drift
  exact ⟨(le_div_iff₀ h.pos).mp (by linarith [h.small]),
    (div_le_iff₀ h.pos).mp (by linarith [h.small])⟩

lemma positive : 0 < l := lt_of_lt_of_le (mul_pos (by norm_num) h.pos) h.bounds.1

lemma sq_bound : 0.99*ℓ^2 ≤ l^2 ∧ l^2 ≤ 1.01*ℓ^2 := by
  have := h.pos
  constructor
  · nlinarith [pow_le_pow_left₀ (by positivity) h.bounds.1 2]
  nlinarith [pow_le_pow_left₀ h.positive.le h.bounds.2 2]

lemma change {v : Plane} (hv : err ℓ v ≤ q) : err l v ≤ τ := by
  have a : |l-ℓ| ≤ τ/100*ℓ := by
    rw [← div_le_iff₀ h.pos,← abs_of_pos h.pos,← abs_div,abs_of_pos h.pos,sub_div,div_self h.pos.ne']
    exact h.drift
  have b : |l^2-ℓ^2| ≤ τ/100*ℓ*(3*ℓ) := by
    rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos h.positive h.pos),mul_comm (l+ℓ)]
    exact mul_le_mul a (by linarith [h.bounds.2,h.pos]) (add_pos h.positive h.pos).le
      ((abs_nonneg _).trans a)
  have lp := h.positive
  unfold err
  rw [← div_self (by positivity : l^2 ≠ 0),← sub_div,abs_div,abs_of_pos (pow_pos lp 2),
    div_le_iff₀ (by positivity)]
  refine (abs_sub_le _ (ℓ^2) _).trans ?_
  rw [abs_sub_comm (ℓ^2)]
  exact (add_le_add (err_sq h.pos hv) b).trans (by
    linarith [mul_le_mul_of_nonneg_right h.hi (sq_nonneg ℓ),
      mul_le_mul_of_nonneg_left h.sq_bound.1 h.tau.le,mul_nonneg h.tau.le (sq_nonneg ℓ)])

lemma area {u v : Plane} (a : err ℓ u ≤ q) (b : err ℓ v ≤ q) (c : err ℓ (v-u) ≤ q)
    (e : 0 < Local.cross u v) : 3/4 ≤ Local.cross u v / l^2 := by
  have bound (w) (hw : err ℓ w ≤ q) :
      0.99*ℓ^2 ≤ ‖w‖^2 ∧ ‖w‖^2 ≤ 1.01*ℓ^2 := by
    have t := abs_le.mp (err_sq h.pos hw)
    have z := mul_le_mul_of_nonneg_right (show q ≤ 0.01 by linarith [h.small,h.hi]) (sq_nonneg ℓ)
    constructor <;> linarith
  obtain ⟨a₁,a₂⟩ := bound _ a
  obtain ⟨b₁,b₂⟩ := bound _ b
  have d := bound _ c
  rw [norm_sub_sq_real,real_inner_comm] at d
  have u₁ := pow_le_pow_left₀ (abs_nonneg _) (show |inner ℝ u v| ≤ 0.55*ℓ^2 by
    rw [abs_le]; constructor <;> linarith [sq_nonneg ℓ]) 2
  rw [sq_abs] at u₁
  have t := mul_le_mul a₁ b₁ (by positivity) (sq_nonneg _)
  rw [le_div_iff₀ (pow_pos h.positive 2)]
  refine le_trans (b := 0.8*ℓ^2) (by linarith [h.sq_bound.2,sq_nonneg ℓ]) ?_
  apply le_of_sq_le_sq _ e.le
  rw [cross_sq]
  linarith [sq_nonneg (ℓ^2)]

end Frozen

lemma tol_bounds {a : Params} (h : 0 < a.τ) (i : ℕ) :
    0 < a.tol i ∧ a.tol i ≤ a.τ/2 := by
  have e : 1/(i+1:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  unfold Params.tol
  constructor <;> linarith [mul_le_mul_of_nonneg_left e h.le,
    show 0 < a.τ*(1/(i+1:ℝ)) by positivity]

lemma frozen_spacing {r : Run} {j k : ℕ} (sp : r.Spaced j) (ht : 0 < r.a.τ)
    (hs : r.a.τ ≤ 1/1000) (hc : r.a.c ≤ 1/100) (hl : 0 < r.spacing j)
    (hk : k ≤ r.a.topBit j) :
    Frozen (r.spacing j) (r.spacing (birth r.a k)) (r.a.tol j) r.a.τ := by
  obtain ⟨lo,hi⟩ := tol_bounds ht j
  refine ⟨hl,ht,hs,lo,hi,?_⟩
  let i := birth r.a k
  have le : i ≤ j := by
    unfold i birth
    rw [dite_eq_left (show ∃ j, k ≤ r.a.topBit j from ⟨j,hk⟩)]
    exact Nat.find_min' _ hk
  rcases le.eq_or_lt with eq|lt
  · change |r.spacing i / _ - _| ≤ _
    rw [eq,div_self hl.ne',sub_self,abs_zero]
    positivity
  apply (sp.2 i lt).1.trans
  have u : 0 ≤ r.a.tol (i+1)-r.a.tol i := by
    simp only [Params.tol,Nat.cast_add,Nat.cast_one]
    have t : 1/(i+1+1:ℝ) ≤ 1/(i+1:ℝ) := by gcongr; linarith
    linarith [mul_le_mul_of_nonneg_left t ht.le]
  exact (mul_le_mul_of_nonneg_right hc u).trans
    (by linarith [(tol_bounds ht i).1,(tol_bounds ht (i+1)).2])

end Orient.Rec.Fibre
