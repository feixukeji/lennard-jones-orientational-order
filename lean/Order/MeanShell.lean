import Order.StaticLinear
import Order.ShellRate
import Order.ShellDifference
import Order.ShellAtMean

/-! The static stress on one dyadic shell. A single frame and a single
choice of periodic representatives suffice for all lengths. -/
noncomputable section
open LJ hiding phi
open Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l B η L δ C q : ℝ}
    {U : Correction} {n : ℕ} {f : Fans b p y l}

private lemma missed (he : 0 < η) (hb : 5 ≤ B) (hl : 0 < l) (hi : l ≤ 1)
    (sep : separated p η (b.placed p y)) (card : (b.placed p y).card = b.fixed+b.free)
    {E : ℝ} (cost : (b.K.card:ℝ) ≤ E) (k : ℕ) :
    ((interiorSites p b y B l k)ᶜ.card:ℝ) ≤ shallowRate B η*E*((2:ℝ)^k)^2 := by
  have bp : 0 < B := by linarith
  have nn : 0 ≤ E := (Nat.cast_nonneg _).trans cost
  rw [interiorSites,compl_compl]
  have m := Root.exc_card he (show 0 < listDepth B l by unfold listDepth; positivity) sep card k
  refine m.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [mul_comm (shallowRate B η)]
  unfold shallowRate listDepth
  have u : 200*B*l ≤ 200*B := mul_le_of_le_one_right (by positivity) hi
  gcongr

set_option maxHeartbeats 1400000 in
theorem mean_shell (he : 0 < η) (hb : 5 ≤ B) (hc : 0 < C)
    (rig : Rec.Fibre.Mesh.DiscreteRigidity C) :
    ∃ J > 0, ∀ {l L δ q : ℝ} {U : Correction} {b : Record} {p : Period} {y : b.Space}
      {n : ℕ} {f : Fans b p y l} (g : MovingFrame f), g.twist = f.rotation g.angle →
      Regular η L U → PlaneNorm η U δ → 0 ≤ δ → δ ≤ 1 → 2*η < l → l ≤ 1 → 5 ≤ B*l →
      η < p.L → b.K.Nonempty → b.K = univ.image (fun j => p.wrap (b.pin j)) →
      separated p η (b.placed p y) → TightCoverage q →
      (∀ i, (f i).tolerance ≤ 1/100) → (∀ i, Good l q (lifted b p y) (p.wrap (y i))) →
      ∀ v, Root.LiftChoice p b y v (2^n) → 8*2^n ≤ p.L → p.L ≤ 16*2^n →
      ∀ E ≥ (0:ℝ), (b.K.card:ℝ) ≤ E → (∑ i, (f i).tolerance^2) ≤ E →
      (∀ w, (g.path w).energy ≤ 4998*E) → ∀ k : ℕ,
      let V := offsets (B*2^k)
      |Root.deepShell p U b y y v (listDepth B l) k -
        (b.free*phi U V k (triPoint l) +
          l/6*deriv (fun x => phi U V k (triPoint x)) l * radialTotal f g.angle)| ≤
        J*(1/2:ℝ)^k*E := by
  have bp : 0 < B := by linarith
  obtain ⟨K,hK,coeff⟩ := coefficient_mass he bp.le
  obtain ⟨T,hT,taylor⟩ := static_taylor he bp.le
  have kp := zero_lt_one.trans_le hK
  have tp := zero_lt_one.trans_le hT
  refine ⟨shellRate B η C T K,by unfold shellRate offsetConstant shallowRate siteCost; positivity,?_⟩
  intro l L δ q U b p y n f g tw reg norm nd hd gap hi hB span nonempty fixed sep tc
    small good v choice hr width E nn pins tol energy k V
  have pl : 0 < l := by linarith
  have hl : η < l := by linarith
  have up : 0 < discRadius B k := by unfold discRadius; positivity
  let I := interiorSites p b y B l k
  choose c frame sub using fun i : ↥I =>
    choose_frame f pl hb k tc fixed g.labels small good i.val i.property
  let d := fun i => Classical.choice (frame i)
  let A := fun i => (d i).axes g.angle 0
  let z := fun i => (c i).reference (A i)
  let lin := fun i => ∑ j ∈ V, ⟪staticCoeff U l k V j,z i j - triPoint l j⟫
  have shell := Root.shell_at_mean choice hr width reg he pl hb hB nonempty sep g.labels.card k c sub A
  obtain ⟨R,point,bill⟩ := offset_window g I k hb c d pl small hc rig
  have area : spokeError f g.angle ≤ 4998*E := by
    have z := energy ⟨0,fun _ => 0,∅,∅,0⟩
    rw [MovingFrame.path_energy] at z
    exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans z
  have pos : 0 < offsetConstant C := by unfold offsetConstant; positivity
  have paid := bill.trans (mul_le_mul_of_nonneg_left
    (show (∑ i, (f i).tolerance^2) + spokeError f g.angle ≤ 5000*E by linarith)
    (by positivity))
  have size : 1 ≤ B*2^k := (by linarith : 1 ≤ B).trans
    (le_mul_of_one_le_right bp.le (one_le_pow₀ (by norm_num)))
  have room : 2*(B*2^k) ≤ 3/5*discRadius B k := by
    unfold discRadius discLevel
    linarith [(Rec.Fibre.Mesh.window_size hb k).1]
  have miss := missed he hb pl hi sep g.labels.card pins k
  have nn' : 0 ≤ shallowRate B η := sq_nonneg _
  have del : 6*(Iᶜ.card:ℝ) ≤ 6*shallowRate B η*E*(B*2^k)^2 := by
    refine (mul_le_mul_of_nonneg_left miss (by norm_num : (0:ℝ) ≤ 6)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have paths := static_linear g I c d pl size room tw (by positivity) (by positivity)
    energy del reg he.le hl k (coeff reg norm nd l hl k)
  have paid_taylor (i : ↥I) :
      |phi U V k (z i) - phi U V k (triPoint l) - lin i| ≤ T*δ*(1/16:ℝ)^k*(R i)^2 := by
    have zero : z i 0 = 0 := by
      simp [z,DiscChart.reference,DiscChart.patch,chart_origin pl up (c i)]
    have apart := (c i).reference_apart (A i) sep span
      (show B*2^k ≤ 9/10*discRadius B k by linarith) up
    exact taylor reg norm nd l gap k (z i) zero apart _ (point i).1 (point i).2
  have mass := dyadic_bound norm nd (triPoint_zero l) bp.le k (tri_apart hl _)
  rw [Real.norm_eq_abs] at mass
  rw [shell]
  have sc : 0 < siteCost B := by unfold siteCost; positivity
  simpa only [Fintype.card_fin] using
    (shell_difference (I := I) (fun i => phi U V k (z i)) lin R (by positivity :
      0 ≤ T*δ*(1/16:ℝ)^k) (by positivity : 0 ≤ siteCost B*δ*(1/16:ℝ)^k)
      paid paid_taylor paths mass miss).trans (shell_rate hb he hc hT hK pl hi nn nd hd k)

end Orient.Vib
