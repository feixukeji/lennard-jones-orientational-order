import Orient.Evo.Low.Spokes

noncomputable section
open LJ LJ.Local
open scoped Classical
namespace Orient.Evo.Low
open Concrete

abbrev Map := Plane →ₗ[ℝ] Plane
def both (L : Map) := L.prodMap L

lemma columns_add (a b x y : Plane) (L : Map) :
    columns (a+L x) (b+L y) = columns a b + both L (columns x y) := by
  apply Prod.ext
  · rfl
  change (Real.sqrt 3)⁻¹ • ((2:ℝ) • (b+L y)-(a+L x)) =
    (Real.sqrt 3)⁻¹ • ((2:ℝ) • b-a) + L ((Real.sqrt 3)⁻¹ • ((2:ℝ) • y-x))
  rw [map_smul,map_sub,map_smul,← smul_add,smul_add]
  congr 1
  abel

lemma norm_both {L : Map} {c : ℝ} (hc : 0 ≤ c) (hl : ∀ x, ‖L x‖ = c*‖x‖)
    (z : Plane × Plane) : frob (both L z) = c * frob z := by
  change Real.sqrt (‖L z.1‖^2 + ‖L z.2‖^2) = _
  rw [hl,hl,mul_pow,mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]
  rfl

def Square (s : ℕ) (v : Lattice) := v.1.natAbs ≤ 2*s ∧ v.2.natAbs ≤ 2*s

structure Framed (s : ℕ) (L : Map) (a b : Plane) (Y Z : Patch) : Prop where
  edge : ∀ v w, Square s v → Square s w →
    Y v - Y w = ((v.1-w.1) • a + (v.2-w.2) • b) + L (Z v-Z w)

variable {s : ℕ} {L : Map} {a b : Plane} {Y Z : Patch}
namespace Framed
variable (h : Framed s L a b Y Z)
include h

lemma cell_eq (v : Lattice) (q : Square s v) (w : Square s (v+(1,1))) :
    Concrete.cell Y v = columns a b + both L (Concrete.cell Z v) := by
  have q₁ : Square s (v+(1,0)) := ⟨w.1,by simpa using q.2⟩
  have q₂ : Square s (v+(0,1)) := ⟨by simpa using q.1,w.2⟩
  simp only [Concrete.cell]
  rw [h.edge _ _ q₁ q,h.edge _ _ w q₂,h.edge _ _ q₂ q,h.edge _ _ w q₁]
  simp only [Prod.fst_add,Prod.snd_add,add_zero,add_sub_cancel_left,sub_self,one_smul,
    zero_smul,zero_add]
  have e (u x y : Plane) : u+L x+(u+L y) = (u+u)+L (x+y) := by rw [map_add]; abel
  rw [e,e,columns_add,smul_add,← map_smul]
  congr 1
  apply Prod.ext
  · change (2:ℝ)⁻¹ • (a+a) = a
    rw [← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  change (2:ℝ)⁻¹ • ((Real.sqrt 3)⁻¹ • ((2:ℝ) • (b+b) - (a+a))) = _
  rw [smul_comm,← two_smul ℝ a,← two_smul ℝ b,← smul_sub,inv_smul_smul₀
    (by norm_num : (2:ℝ) ≠ 0)]
  rfl

lemma grad_eq (v : Lattice) (n : ℕ) (hn : 0 < n)
    (q : ∀ i < n, ∀ j < n, Square s (v+((i:ℤ),(j:ℤ))) ∧
      Square s (v+((i:ℤ),(j:ℤ))+(1,1))) :
    grad Y n v = columns a b + both L (grad Z n v) := by
  let J := Finset.range n
  have e : ∑ i ∈ J, ∑ j ∈ J, Concrete.cell Y (v+((i:ℤ),(j:ℤ))) =
      ∑ i ∈ J, ∑ j ∈ J, (columns a b + both L (Concrete.cell Z (v+((i:ℤ),(j:ℤ))))) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨u,w⟩ := q i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    exact h.cell_eq _ u w
  unfold J at e
  rw [grad,grad,e]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,← map_sum,
    smul_add,map_smul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  rw [show ((n:ℝ)^2)⁻¹ * (n*n) = 1 by rw [← pow_two,inv_mul_cancel₀ (by positivity)],
    one_smul]

lemma test {d : Lattice} (hd : d ∈ ([(0,0),(1,0),(0,1),(1,1)] : List Lattice))
    (p : 0 < s) :
    grad Y s 0 - grad Y (2*s) (-(s:ℤ) • d) =
      both L (grad Z s 0 - grad Z (2*s) (-(s:ℤ) • d)) := by
  have d₁ : d.1 = 0 ∨ d.1 = 1 := by simp at hd; rcases hd with rfl|rfl|rfl|rfl <;> simp
  have d₂ : d.2 = 0 ∨ d.2 = 1 := by simp at hd; rcases hd with rfl|rfl|rfl|rfl <;> simp
  rw [h.grad_eq 0 s p,h.grad_eq _ (2*s) (by positivity),add_sub_add_left_eq_sub,map_sub]
  · intro i hi j hj
    rcases d₁ with e|e <;> rcases d₂ with f|f <;>
      simp [Square,e,f] <;> omega
  intro i hi j hj
  simp [Square]
  omega

def bend (Y : Patch) :=
  let u := Y (1,0)-Y 0
  let v := Y (0,1)-Y 0
  let w := Y (-1,1)-Y 0
  columns u v - columns (v-w) v

lemma bend_eq (p : 0 < s) : bend Y = both L (bend Z) := by
  have e : Square s 0 := by simp [Square]
  have d : Square s (1,0) := by simp [Square]; omega
  have f : Square s (0,1) := by simp [Square]; omega
  have g : Square s (-1,1) := by simp [Square]; omega
  unfold bend
  dsimp only
  rw [h.edge _ _ d e,h.edge _ _ f e,h.edge _ _ g e]
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,zero_smul,one_smul,neg_one_smul,
    add_zero,zero_add]
  have t (x y : Plane) : b+L x - (-a+b+L y) = a+L (x-y) := by rw [map_sub]; abel
  rw [t,columns_add,columns_add,add_sub_add_left_eq_sub,map_sub]

end Framed
end Orient.Evo.Low
