import SunHu.SectorMass

/-! The comparison kernel retains no image interactions, and uses
a growing central part of the exterior. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff SunHu.Spec
open MeasureTheory Filter Real Topology
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Period

def oldD (p : Powers) (β μ : ℝ) (Y : Config) : Density :=
  fun _ x => LowStatement.boltz p.m p.n β μ Y x
def newD (p : Powers) (R β μ : ℝ) (U : Window) (Y : Config) : Density :=
  fun _ x => ENNReal.ofReal (exp (exponent p R β μ U Y x))

variable {p : Powers} {β μ : ℝ} {U W D : Window} {Y : Config} {A : Set Config} {H : ℕ}

theorem empty_new (p : Powers) (β μ R : ℝ) (U : Window) (Y : Config) (x : Fin 0 → Plane) :
    newD p R β μ U Y 0 x = 1 := by
  simp [newD,exponent,std,Gen.energy,outerV,change,pairs,im]

theorem unnormalized (p : Powers) (β μ : ℝ) (D : Window) (Y : Config) (m : MeasurableSet A) :
    vac D.carrier * mass D (restrict (oldD p β μ Y) Y A) = law p β μ D.carrier Y A := by
  rw [←lintegral_indicator_one m,expectation _ _ _ _ _ (measurable_one.indicator m)]
  rfl

theorem normalized (p : Powers) (β μ : ℝ) (D : Window) {Y : Config}
    (hb : 0 < β) (d : Decays p Y) (m : MeasurableSet A) :
    mass D (restrict (oldD p β μ (Y.out D.carrier)) (Y.out D.carrier) A) =
      mass D (oldD p β μ (Y.out D.carrier))*kernel p β μ D.carrier Y A := by
  let Z := partOut p.m p.n β μ D.carrier (Y.out D.carrier)
  have kt : Z ≠ ⊤ := Z_finite (dout d D.carrier) hb μ D
  have vp : vac D.carrier ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have up : Z ≠ 0 :=
    ((ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le (GB.partOut_ge _ _ _ _ _ _)).ne'
  have eq : vac D.carrier*mass D (oldD p β μ (Y.out D.carrier)) = Z := rfl
  apply (ENNReal.mul_right_inj vp ENNReal.ofReal_ne_top).mp
  rw [unnormalized p β μ D _ m,←mul_assoc,eq,kernel,Measure.smul_apply,smul_eq_mul]
  exact (ENNReal.mul_inv_cancel_left up kt).symm


theorem truncated_eq (p : Powers) (β μ : ℝ) (hb : 0 < β) (D : Window)
    (outside : ∀ x ∈ Y.1, x ∉ D.carrier) (g : Good Y)
    (m : MeasurableSet A) (locality : ∀ X Z, Agrees H X Z → (X ∈ A ↔ Z ∈ A)) :
    mass D (restrict (oldD p β μ (trim Y H)) Y A) =
      mass D (oldD p β μ (trim Y H))*kernel p β μ D.carrier (trim Y H) A := by
  have f : ∀ x ∈ (trim Y H).1, x ∉ D.carrier := fun x h => outside _ h.1
  have e := normalized p β μ D hb
    (smaller (Y:=trim Y H) (good_decay p g).1 (fun _ a => a.1)) m
  rw [fresh_out f] at e
  apply Eq.trans _ e
  apply mass_congr
  intro k x _ _
  have u : Agrees H (Y.add x) ((trim Y H).add x) := by
    intro z hz
    simp only [Config.add,trim,Config.inn_carrier,Set.mem_union,Set.mem_inter_iff,
      mem_closedBall_zero_iff.mpr hz,and_true]
  have b := locality _ _ u
  simp only [restrict,Set.indicator,b,Pi.one_apply]

theorem weight_split (p : Powers) (R β μ : ℝ) (d : Division W U D)
    (outside : ∀ z ∈ Y.1, z ∉ D.carrier) (dec : Decays p Y)
    (f : Config → ℝ≥0∞) :
    Unordered.base D.carrier Y (fun X => weight p R β μ W X * f X) =
    weight p R β μ U Y * mass D (fun k x => newD p R β μ U Y k x * f (Y.add x)) := by
  have t : weight p R β μ U Y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [←mass_const_mul _ _ t]
  refine mass_congr (f:=fun _ x => weight p R β μ W (Y.add x) * f (Y.add x)) ?_
  intro k x j b
  rw [factor_insert p R β μ d outside dec j b,mul_assoc]
  rfl

end SunHu.Period

