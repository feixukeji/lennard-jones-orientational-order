import Orient.Vib.Gra.Count
import Orient.Vib.Gra.Twist

/-! Shallow vertices and the cost of deleting all twelve oriented paths
through their roots. Distances are measured directly on the period. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Vib

variable {b : Record} {p : Period} {y : b.Space} {η l r : ℝ}

def shallow (p : Period) (b : Record) (y : b.Space) (r : ℝ) :=
  univ.filter fun i => ∃ x ∈ b.K, sepDist p (y i) x < r

theorem shallow_count (hη : 0 < η) (hr : 0 < r)
    (sep : separated p η (b.placed p y)) (card : (b.placed p y).card = b.fixed+b.free) :
    ((shallow p b y r).card:ℝ) ≤ b.K.card*(4*r/η+5)^2 := by
  let S := fun x => univ.filter fun i => sepDist p (y i) x < r
  have each (x : Plane) : ((S x).card:ℝ) ≤ (4*r/η+5)^2 := by
    choose z wrap e _ using fun i => close_copy p x (y i) hr
    have g : Sep η z (S x) := by
      intro i _ j _ ne
      have h := sep _ (placed_mem i) _ (placed_mem j) (by
        intro h
        have hi : (Sum.inr i : Root.Labels b) = Sum.inr j := labels_injective card h
        exact ne (Sum.inr.inj hi))
      have a := sep_le_wrap p (z i) (z j)
      rw [wrap,wrap] at a
      exact h.le.trans a
    exact Root.count_disc hη hr.le g x (fun i hi => e _ (mem_filter.mp hi).2)
  have eq : shallow p b y r = b.K.biUnion S := by
    ext i
    simp [shallow,S]
  rw [eq]
  have w := sum_le_sum (s := b.K) fun x _ => each x
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at w
  exact (Nat.cast_le.mpr card_biUnion_le).trans w

def exceptions (p : Period) (b : Record) (y : b.Space) (r : ℝ) :=
  shallow p b y r ×ˢ (univ : Finset (Fin 6))

lemma exception_bound (hη : 0 < η) (hr : 0 < r)
    (sep : separated p η (b.placed p y)) (card : (b.placed p y).card = b.fixed+b.free)
    (n : ℕ) :
    ((exceptions p b y (r*(1+n))).card:ℝ) ≤
      (6*b.K.card*(4*r/η+5)^2)*(1+(n:ℝ))^2 := by
  have h := shallow_count hη (by positivity : 0 < r*(1+(n:ℝ))) sep card
  rw [exceptions,card_product,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  have w : 4*(r*(1+(n:ℝ)))/η+5 ≤ (4*r/η+5)*(1+(n:ℝ)) := by
    simp only [div_eq_mul_inv]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [show 6*(b.K.card:ℝ)*(4*r/η+5)^2*(1+(n:ℝ))^2 =
    b.K.card*((4*r/η+5)*(1+(n:ℝ)))^2*6 by ring]
  exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) w 2) (Nat.cast_nonneg _))) (by norm_num)

namespace PathData
variable {E : Type} [Fintype E] (a : PathData E)

lemma energy_nn : 0 ≤ a.energy := sum_nonneg fun _ _ => by positivity

theorem charge_bound {s : Finset E} {B : ℝ} (hs : (s.card:ℝ) ≤ B*(1+(a.n:ℝ))^2) :
    a.charge s ≤ (12*a.energy+B)*(1+(a.n:ℝ))^3 := by
  have le : (a.n:ℝ) ≤ 1 + (a.n:ℝ) := by linarith
  have x := pow_le_pow_left₀ (Nat.cast_nonneg _) le 3
  have y := pow_le_pow_left₀ (Nat.cast_nonneg _) le 2
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right x a.energy_nn,
    mul_le_mul_of_nonneg_right y (show 0 ≤ (1+(a.n:ℝ))*a.energy by
      exact mul_nonneg (by positivity) a.energy_nn),
    mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1+(a.n:ℝ))]

end PathData

variable {f : Fans b p y l} {g : MovingFrame f}

theorem MovingFrame.charge_bound {v : Route b} {E B : ℝ} (h : (g.path v).energy ≤ E)
    (s : (v.omitPos.card:ℝ) ≤ B*(1+(v.n:ℝ))^2)
    (t : (v.omitNeg.card:ℝ) ≤ B*(1+(v.n:ℝ))^2) :
    g.charge v ≤ (|l/12| * (24*E+2*B)) * (‖v.coeff‖*(1+(v.n:ℝ))^3) := by
  have a := (g.path v).charge_bound (s := v.omitPos) (B := B) s
  have b := (g.path v).charge_bound (s := v.omitNeg) (B := B) t
  have w : (g.path v).charge v.omitPos + (g.path v).charge v.omitNeg ≤
      (24*E+2*B)*(1+(v.n:ℝ))^3 := by
    change _ ≤ (24*E+2*B)*(1+((g.path v).n:ℝ))^3
    linarith only [a,b,mul_le_mul_of_nonneg_right h
      (by positivity : 0 ≤ (1+((g.path v).n:ℝ))^3)]
  unfold charge
  exact (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ |l/12| * ‖v.coeff‖)).trans_eq (by ring)

def Expansion.thirdMoment (e : Expansion g) :=
  ∑ i, ‖(e.route i).coeff‖*(1+((e.route i).n:ℝ))^3

theorem Expansion.charge_bound (e : Expansion g) {E B : ℝ}
    (h : ∀ i, (g.path (e.route i)).energy ≤ E)
    (s : ∀ i, ((e.route i).omitPos.card:ℝ) ≤ B*(1+((e.route i).n:ℝ))^2)
    (t : ∀ i, ((e.route i).omitNeg.card:ℝ) ≤ B*(1+((e.route i).n:ℝ))^2) :
    ∑ i, g.charge (e.route i) ≤ |l/12| * (24*E+2*B) * e.thirdMoment := by
  rw [thirdMoment,mul_sum]
  exact sum_le_sum fun i _ => MovingFrame.charge_bound (h i) (s i) (t i)

end Orient.Vib
