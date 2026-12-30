import Order.JointLists

noncomputable section
open LJ hiding phi
open Finset Real
namespace Orient.Vib.Mod
open Concrete

lemma shift_line (x h : ℝ) (q v : Patch) (s t : ℝ) :
    triPoint (x+t*h) + s • (q+t • v) =
      (triPoint x + s • q) + t • (h • triPoint 1 + s • v) := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply]
  rw [Local.triPoint_smul (x+t*h),Local.triPoint_smul x,add_smul,mul_smul,smul_add,
    smul_comm s t,smul_add,add_add_add_comm]

theorem term_second {η B : ℝ} (he : 0 < η) (hb : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a : Params} {L δ x : ℝ} {U : Correction}, listRadius a = B →
      Regular η L U → PlaneNorm η U δ → 0 ≤ δ → η < x →
      ∀ (k : ℕ) (h : ℝ), ∃ d e, Line (fun t : ℝ => terms a U (x+t*h) k) d e ∧
        |e| ≤ C*δ*(3/32:ℝ)^k*(((2:ℝ)^k)^2*h^2) := by
  obtain ⟨A,ha,f⟩ := phi_line he hb
  let C := A*(1+B)^2
  have ge : A ≤ C := le_mul_of_one_le_right (zero_le_one.trans ha)
    (one_le_pow₀ (le_add_of_nonneg_right hb))
  refine ⟨C,ha.trans ge,?_⟩
  intro a L δ x U rad reg norm hd hx k h
  let v := h • triPoint 1
  have p (i) (hi : i ∈ offsets (B*2^k)) : ‖v i‖ ≤ |h| * (B*2^k) := by
    unfold v
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((offsets_iff _ _).mp hi).2 (abs_nonneg _)
  obtain ⟨d,e,line,_,_,b⟩ := f reg norm hd k (triPoint x) v _ (triPoint_zero _)
    (by simp [v,triPoint_zero]) (tri_apart hx _) (by positivity) p
  refine ⟨d,e,line.congr (.of_forall fun t => ?_),b.trans ?_⟩
  · have eq : triPoint (x+t*h) = triPoint x + t • v := by
      funext i
      rw [Local.triPoint_smul (x+t*h),Pi.add_apply,Pi.smul_apply,Local.triPoint_smul x,
        add_smul,mul_smul]
      rfl
    simp only [terms,rad,eq]
  have cp := zero_le_one.trans ha
  rw [mul_pow (|h|),sq_abs,mul_pow B]
  calc
    _ = A*B^2*δ*(1/16:ℝ)^k*(((2:ℝ)^k)^2*h^2) := by ring
    _ ≤ _ := by
      have u : A*B^2 ≤ C := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hb (le_add_of_nonneg_left zero_le_one) 2) cp
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right u hd)
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/16:ℝ) ≤ 3/32) k)
        (by positivity) (mul_nonneg (zero_le_one.trans (ha.trans ge)) hd)) (by positivity)

end Orient.Vib.Mod
