import Order.SpinPieces

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} {m : ℕ}
    (G : Net b p y l q)

abbrev TestType (m : ℕ) := Σ k : Fin (m+1), Mod.Test k.val

def wallSpin (a : Params) (θ : G.Angles) (n : ℕ) (i : TestIndex b m) (z : InputVec b) :
    InputVec b →L[ℝ] ℝ :=
  (fderiv ℝ (Mod.penalty (Radial.join n)) (G.operator a i z)).comp
    (G.physicalOp (G.toFrames θ) a i - G.operator a i)

def wallOffset (a : Params) (θ : G.Angles) (n : ℕ) (i : TestIndex b m) (z : InputVec b) :=
  fderiv ℝ (Mod.penalty (Radial.join n)) (G.operator a i z) (G.wallBase (G.toFrames θ) a i)

def spinRate (k : ℕ) := (1/16:ℝ)^k

lemma spinRate_pos (k) : 0 < spinRate k := by unfold spinRate; positivity

lemma wall_split_drift (a : Params) (θ : G.Angles) (n : ℕ) (I : Finset (TestIndex b m))
    (z : InputVec b) :
    G.wallLinear (G.toFrames θ) a n I z =
      (∑ i ∈ I, G.wallOffset a θ n i z) + ∑ i ∈ I, G.wallSpin a θ n i z z := by
  simp only [wallLinear,linearFee,wallSpin,wallOffset,map_add,sum_add_distrib,
    ContinuousLinearMap.comp_apply]

lemma spin_eval (a : Params) (θ : G.Angles) (i : TestIndex b m) (x : InputVec b) :
    (G.physicalOp (G.toFrames θ) a i - G.operator a i) x =
      (√(2^i.2.1.val)/(a.b*√a.β)) • testCoords i (G.shiftRead θ (G.root i.1) x) := by
  rw [G.physical_error]
  congr 2
  funext v
  unfold shiftRead misalignment
  rw [G.local_root]
  rfl

lemma spin_support (a : Params) (θ : G.Angles) (n : ℕ) (i : TestIndex b m)
    (z u : InputVec b)
    (eq : ∀ v : Lattice, (hex v:ℝ) ≤ 4*(2:ℝ)^i.2.1.val →
       G.lift ((flatten b).symm u) (move G.frame v (G.root i.1)).1 =
       G.lift ((flatten b).symm z) (move G.frame v (G.root i.1)).1) :
    G.wallSpin a θ n i z u = G.wallSpin a θ n i z z := by
  have e : testCoords i (G.shiftRead θ (G.root i.1) u-G.shiftRead θ (G.root i.1) z) = 0 := by
    apply norm_eq_zero.mp
    have bound := testCoords_bound i (G.shiftRead θ (G.root i.1) u-G.shiftRead θ (G.root i.1) z)
      (le_refl (0:ℝ)) fun v hv => by
        rw [Pi.sub_apply,G.shift_agrees θ _ _ _ _ (eq v (by exact_mod_cast Rec.Fibre.in_ball.mp hv)),
          sub_self,norm_zero]
        norm_num
    exact le_antisymm (le_of_sq_le_sq (by linarith only [bound]) le_rfl) (norm_nonneg _)
  rw [map_sub,sub_eq_zero] at e
  rw [wallSpin,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,spin_eval,spin_eval,e]

lemma spin_small (a : Params) (θ : G.Angles) (i : TestIndex b m) (x : InputVec b)
    (hb : 1 ≤ a.β) (small : ∀ j, ‖(flatten b).symm x j‖ ≤ 2)
    {ρ : ℝ} (hr : 0 < ρ) (deep : ρ ≤ G.distance (G.root i.1)) :
    ‖(G.physicalOp (G.toFrames θ) a i - G.operator a i) x‖^2 ≤
      wallScale a i.2.1.val * (55296*(16*G.patchBill θ (G.root i.1) (4*2^i.2.1.val)/ρ^2)) := by
  have nn := G.patchBill_nn θ (G.root i.1) (4*2^i.2.1.val)
  have h := testCoords_bound i (G.shiftRead θ (G.root i.1) x)
    (by positivity : 0 ≤ 16*G.patchBill θ (G.root i.1) (4*2^i.2.1.val)/ρ^2)
    (fun v hv => G.shift_small θ x small deep hr (Rec.Fibre.in_ball.mp hv))
  rw [G.spin_eval,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,sq_sqrt (by positivity),
    mul_pow,sq_sqrt (zero_le_one.trans hb),← div_div,wallScale]
  exact mul_le_mul (div_le_self (by positivity) hb) h (sq_nonneg _) (by positivity)

end Orient.Vib.Pinned.Net
