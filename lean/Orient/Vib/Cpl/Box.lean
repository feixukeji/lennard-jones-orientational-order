import Orient.Vib.Cpl.Moments
import Orient.Vib.Cpl.Iteration

/-! The energy of a discrepancy on a finite set of sites in the common
chart. The edge enumeration may use either orientation. -/
noncomputable section
open MeasureTheory Finset
namespace Orient.Vib.Cpl

structure Box (k : ℕ) where
  n : ℕ
  p : ℕ
  site : Fin n → Fin 2 → Vec k
  edge : Fin p → Fin n × Fin n

variable {d e k : ℕ} (U : Law d k) (V : Law e k)

def factor (r m : ℝ) := Real.sqrt (max 1 (m*r))
def weight (r m : ℝ) := (max 1 (m*r))^2/r^2

lemma factor_ge (r m : ℝ) : 1 ≤ factor r m :=
  Real.one_le_sqrt.mpr (le_max_left _ _)

lemma weight_pos {r : ℝ} (hr : 0 < r) (m : ℝ) : 0 < weight r m := by
  unfold weight; positivity

def energy {ι : Type} [Fintype ι] (u : ι → Vec k) (z : Sample d e) :=
  ∑ i, W U V (u i) z ^ 2

namespace Box
variable (S : Box k)

def diff (i : Fin S.p × Fin 2) :=
  S.site (S.edge i.1).1 i.2 - S.site (S.edge i.1).2 i.2

def absDir (i : Fin S.n × Fin 2) := S.site i.1 i.2

def ctrDir (i : Fin S.n × Fin 2) :=
  S.site i.1 i.2 - (S.n : ℝ)⁻¹ • ∑ a, S.site a i.2

def dir (r m : ℝ) := if 1 ≤ m*r then S.absDir else S.ctrDir

def total (r m : ℝ) (z : Sample d e) :=
  energy U V S.diff z + weight r m * energy U V (S.dir r m) z

def G (J : Plan d e) := ∫ z, energy U V S.diff z ∂J
def F (J : Plan d e) := ∫ z, energy U V S.absDir z ∂J
def Fc (J : Plan d e) := ∫ z, energy U V S.ctrDir z ∂J

def Rough (C r m : ℝ) :=
  S.p ≤ C*r^2 ∧ S.n ≤ C*r^2 ∧
  (∀ i, U.dual C (S.diff i) ∧ V.dual C (S.diff i)) ∧
  ∀ i, U.dual (C/weight r m) (S.dir r m i) ∧ V.dual (C/weight r m) (S.dir r m i)

variable {U V} {S : Box k} {J : Plan d e} {r m C : ℝ}

lemma energy_int (hj : Coupled U.P V.P J) {ι : Type} [Fintype ι] (u : ι → Vec k) :
    Integrable (energy U V u) J :=
  integrable_finsetSum _ fun i _ => square_int hj (u i)

lemma total_int (hj : Coupled U.P V.P J) (S : Box k) (r m : ℝ) :
    Integrable (S.total U V r m) J :=
  (energy_int hj _).add ((energy_int hj _).const_mul _)

lemma total_nn (hr : 0 < r) (z : Sample d e) : 0 ≤ S.total U V r m z := by
  have := weight_pos hr m
  unfold total energy
  positivity

lemma integral_total (hj : Coupled U.P V.P J) (S : Box k) (r m : ℝ) :
    (∫ z, S.total U V r m z ∂J) =
      S.G U V J + weight r m * (if 1 ≤ m*r then S.F U V J else S.Fc U V J) := by
  unfold total dir
  rw [integral_add (energy_int hj _) ((energy_int hj _).const_mul _),integral_const_mul]
  split <;> rfl

private lemma count (bl : BrascampLieb) (hj : Coupled U.P V.P J) (hc : 0 ≤ C)
    {n : ℕ} {u : Fin n × Fin 2 → Vec k} (h : ∀ i, U.dual C (u i) ∧ V.dual C (u i)) :
    Budget J (energy U V u) (n*2*(4*C)) := by
  have b := Budget.sum (s := univ) fun i _ => square_bound bl hj hc (h i).1 (h i).2
  simpa using! b

lemma terminal (bl : BrascampLieb) (hj : Coupled U.P V.P J) (hc : 0 ≤ C) (hr : 0 < r)
    (h : S.Rough U V C r m) :
    (∫ z, S.total U V r m z ∂J) ≤ 16*C^2*r^2 := by
  have p := weight_pos hr m
  refine ((count bl hj hc h.2.2.1).add
    ((count bl hj (div_nonneg hc p.le) h.2.2.2).mul p.le)).2.trans ?_
  calc
    _ ≤ C*r^2*2*(4*C) + weight r m*(C*r^2*2*(4*(C/weight r m))) := by
      gcongr
      · exact h.1
      exact h.2.1
    _ = _ := by field_simp; ring

private lemma center_le (u : Fin S.n → ℝ) (a : ℝ) (ha : (S.n:ℝ)*a = ∑ i, u i) :
    ∑ i, (u i - a)^2 ≤ ∑ i, u i ^ 2 := by
  simp_rw [show ∀ t : ℝ, (t-a)^2 = t^2-2*a*t+a^2 by intro t; ring,
    sum_add_distrib,sum_sub_distrib,← mul_sum,← ha,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  linarith [show 0 ≤ (S.n:ℝ)*a^2 by positivity]

lemma Fc_le (hj : Coupled U.P V.P J) (S : Box k) : S.Fc U V J ≤ S.F U V J := by
  refine integral_mono (energy_int hj _) (energy_int hj _) fun z => ?_
  unfold energy
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (f := fun i o =>
    W U V (S.absDir (i,o)) z ^ 2)]
  refine sum_le_sum fun o _ => ?_
  let u := fun i => W U V (S.site i o) z
  have eq (i) : W U V (S.ctrDir (i,o)) z = u i - (S.n:ℝ)⁻¹ * ∑ i, u i := by
    simp only [ctrDir,u,W,Couple.delta,map_sub,map_smul,map_sum,inner_sub_left,
      real_inner_smul_left,sum_inner,sum_sub_distrib]
    ring
  simp_rw [eq]
  apply center_le (S := S) u
  rcases Nat.eq_zero_or_pos S.n with h|h
  · have : IsEmpty (Fin S.n) := Fin.isEmpty_iff.mpr h
    simp [h]
  exact mul_inv_cancel_left₀ (by positivity) _

end Box
end Orient.Vib.Cpl
