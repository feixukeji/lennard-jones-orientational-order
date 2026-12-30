import Orient.Evo.Dyn.Differentiate
import Orient.Evo.Dyn.Weak
import Orient.Evo.Dyn.Current

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

def RealBorel (f : Cloud → ℝ) :=
  ∀ (α : Type) [MeasurableSpace α] {X : α → Cloud}, Many X → Measurable fun a => f (X a)

def masked (r : Run) (j : ℕ) (p : Period) (f : Cloud → ℝ) (X : Cloud) :=
  if r.sectorOK j p X then f X else 0

def weight (r : Run) (j : ℕ) (p : Period) := masked r j p (r.W j p)

def inflow (r : Run) (j : ℕ) (p : Period) (t : ℝ) (X : Cloud) :=
  rate r j p X t (r.flow j t)

structure Stage (r : Run) (j : ℕ) (p : Period) : Prop where
  s : Schedule r (j+1) p
  cold : r.a.Cold
  prop : r.Propagated j
  z : r.Z j p ≠ ⊤
  exit : ∀ X, r.exitRate j p X ∈ Icc 0 (intensity r j p)
  rate : ∀ t ∈ unitTime, ∀ X, r.sectorOK j p X → inflow r j p t X ≤ jumpBound r j p
  w : RealBorel (weight r j p)
  out : RealBorel (r.exitRate j p)
  kernel : KernelMeas r j p
  bits : BitMeas r p
  size : ChangeSize r

variable {r : Run} {j : ℕ} {p : Period} {α : Type} [MeasurableSpace α]
  {a : Params} {U : Correction}

lemma in_cell {X : Cloud} (h : r.sectorOK j p X) : inCell p X := by
  rintro q e
  cases e
  exact fun z hz => (h.2 z hz).1

lemma masked_meas {f : Cloud → ℝ} (m : RealBorel f) : RealBorel (masked r j p f) :=
  fun _ _ _ h => Measurable.ite (sector_meas _ _ _ h) (m _ h) measurable_const

lemma flow_meas {V : Correction} {L : ℝ} (reg : Regular r.a.η L V) (hp : L ≤ p.L) :
    RealBorel (masked r j p (V p)) := by
  have e : masked r j p (V p) = masked r j p (safe p r.a.η V) := by
    funext X
    by_cases h : r.sectorOK j p X
    · simp [masked,h,safe,in_cell h,h.1]
    simp [masked,h]
  rw [e]
  exact masked_meas fun _ _ _ h => safe_meas reg (by rintro q e; cases e; exact hp) h

lemma weight_measurable (s : Schedule (run a U) (j+1) p) (h : (run a U).Input j)
    (b : BitMeas (run a U) p) : RealBorel (weight (run a U) j p) := by
  let r := run a U
  let E := fun X => if separated p a.η X ∧ inCell p X then p.energy a.w.m a.w.n (points X) else 0
  let F := fun X => Real.exp (r.chem j p X + (-a.β * E X + safe p a.η (r.U j) X)) *
    hardFactor a.η p X * r.bits j p X X
  have e : weight r j p = masked r j p F := by
    funext X
    by_cases ok : r.sectorOK j p X
    · have hx : separated p a.η X := ok.1
      simp only [weight,masked,ok,↓reduceIte,F,E,hx,in_cell ok,and_self,safe,Run.W,Run.smooth]
      rfl
    simp [weight,masked,ok]
  change RealBorel (weight r j p)
  rw [e]
  apply masked_meas
  intro δ _ X m
  have d := masked_energy a.w p a.η s.η m
  have q := safe_meas (p := some p) (h.1 _ le_rfl).1
    (by rintro _ eq; cases eq; exact s.minL _ (Nat.le_succ _)) m
  exact (((chem_meas a U j p m).add ((d.const_mul (-a.β)).add q)).exp.mul
    (hard_meas p a.η m)).mul (bits_meas b j m m)

lemma exit_le (v : a.Valid) (c : a.Cold) (U : Correction) (j : ℕ) (p : Period) (X : Cloud) :
    (run a U).exitRate j p X ≤ intensity (run a U) j p := by
  let r := run a U
  have k : 0 < r.a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have β : 0 < r.a.β := c.1
  rw [Run.exitRate,intensity,← p.domain_real]
  refine div_le_div_of_nonneg_right ((le_abs_self _).trans ?_) (sq_nonneg _)
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const p.domain_lt_top
  intro z _
  have n : 0 ≤ r.prelim j p z X :=
    Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => le_max_left _ _
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ r.a.κ*r.a.β*r.prelim j p z X /
    (1+r.prelim j p z X) by positivity),div_le_iff₀ (by positivity : 0 < 1+r.prelim j p z X)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

namespace Stage
variable (h : Stage r j p)
include h

lemma input_meas (t : ℝ) (ht : t ∈ unitTime) :
    RealBorel (masked r j p (r.flow j t p)) :=
  flow_meas (h.prop.2.2.2.2 t ht).1 (h.s.minL (j+1) le_rfl)

lemma rate_meas (t : ℝ) (ht : t ∈ unitTime) :
    RealBorel (masked r j p (inflow r j p t)) := by
  intro δ _ X m
  refine deriv_meas (f := fun u i => masked r j p (r.flow j u p) (X i))
    ht (fun i => ?_) (fun u hu => h.input_meas u hu _ m)
  by_cases ok : r.sectorOK j p (X i)
  · simp only [masked,ok,↓reduceIte]
    exact ((h.prop.2.2.2.2 t ht).2.1 p (h.s.minL (j+1) le_rfl) _ ok).2
  simp only [masked,ok,↓reduceIte]
  exact hasDerivWithinAt_const _ _ _

lemma current_meas (t : ℝ) (ht : t ∈ unitTime) : Borel (current r j p t) := by
  intro δ _ X m
  have a := h.input_meas t ht _ m
  have b := h.input_meas 0 (left_mem_Icc.mpr zero_le_one) _ m
  rw [h.prop.1] at b
  convert ((h.w _ m).mul ((((h.out _ m).const_mul (-t)).add a).sub b).exp).ennreal_ofReal using 1
  funext i
  by_cases ok : r.sectorOK j p (X i) <;> simp [current,masked,weight,ok]

lemma weight_nn {X : Cloud} (ok : r.sectorOK j p X) : 0 ≤ r.W j p X :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (hard_unit _ _ _).1)
    (bits_unit (h.s.gates _ (Nat.le_succ _)) (h.s.minL _ (Nat.le_succ _)) ok).1

lemma cur_diff (X : Cloud) (t : ℝ) (ht : t ∈ unitTime) :
    HasDerivWithinAt (fun u => (current r j p u X).toReal)
      ((current r j p t X).toReal * (inflow r j p t X - r.exitRate j p X)) unitTime t := by
  by_cases ok : r.sectorOK j p X
  · have nn (u : ℝ) : 0 ≤ r.W j p X *
        Real.exp (-u*r.exitRate j p X + r.flow j u p X - r.U j p X) :=
      mul_nonneg (h.weight_nn ok) (Real.exp_pos _).le
    simp only [current,ok,↓reduceIte,ENNReal.toReal_ofReal (nn _)]
    have a : HasDerivWithinAt (fun u => r.flow j u p X) (inflow r j p t X) unitTime t :=
      ((h.prop.2.2.2.2 t ht).2.1 p (h.s.minL (j+1) le_rfl) _ ok).2
    have u := ((((hasDerivWithinAt_id t unitTime).neg.mul_const (r.exitRate j p X)).add a).sub_const
      (r.U j p X)).exp.const_mul (r.W j p X)
    convert u using 1 <;> first | rfl | simp only [Pi.neg_apply,Pi.add_apply,id]; ring
  simp only [current,ok,↓reduceIte,ENNReal.toReal_zero,zero_mul]
  exact hasDerivWithinAt_const _ _ _

end Stage
end Orient.Evo.Dyn
