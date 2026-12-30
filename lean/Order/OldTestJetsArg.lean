import Order.StarJets
import Orient.Swap.Loc.Affine

noncomputable section
open LJ LJ.Local Set Filter Real Topology
open scoped Classical
namespace Orient.Swap.Jet.OldTest
open Concrete

variable {X : Cloud} {R : ℝ} {d e : ℕ} {P Q : Map → Plane}

def V (X : Cloud) (R : ℝ) (d : ℕ) (P : Map → Plane) :=
  ∀ i, polynomialArg X R d (fun u => P u i)

lemma V.raise (h : V X R d P) (hr : 1 ≤ R) (le : d ≤ e) : V X R e P :=
  fun i => (h i).raise hr le

lemma V.congr (h : V X R d P) (eq : P =ᶠ[𝓝 (id : Map)] Q) : V X R d Q := by
  intro i
  have t := eq.mono fun _ b => congrArg (fun v : Plane => v i) b
  exact ⟨(h i).1.congr t,(h i).2.congr t⟩

lemma V.add (h : V X R d P) (g : V X R d Q) (hr : 2 ≤ R) :
    V X R (d+1) (fun u => P u+Q u) := fun i => (h i).add (g i) hr

lemma V.sub (h : V X R d P) (g : V X R d Q) (hr : 2 ≤ R) :
    V X R (d+1) (fun u => P u-Q u) := fun i => (h i).sub (g i) hr

lemma V.neg (h : V X R d P) : V X R d (fun u => -P u) := fun i => (h i).neg

lemma V.smul (h : V X R d P) {c : ℝ} (hc : |c| ≤ 1) :
    V X R d (fun u => c • P u) := by
  intro i
  exact ((show Radial.Fits X (R^d) _ from h i).scale c).mono
    (mul_le_of_le_one_left (h i).2.nonneg hc)

lemma V.const (X : Cloud) {v : Plane} (h : ‖v‖ ≤ R^d) : V X R d (fun _ => v) :=
  fun i => polynomialArg.const X ((PiLp.norm_apply_le v i).trans h)

lemma V.sq (h : V X R d P) (hr : 512 ≤ R) :
    polynomialArg X R (d+d+1) (fun u => ‖P u‖^2) := by
  have c : ContinuousAt P id := by
    rw [show P = fun u => WithLp.toLp 2 (fun i => P u i) from rfl]
    exact (PiLp.continuous_toLp 2 _).continuousAt.comp
      (continuousAt_pi.mpr fun i => (h i).1)
  exact plane_norm_sq_jets hr c fun i => (h i).2

lemma V.mean {F : Map → Patch} {I : Finset Lattice} (hr : 1 ≤ R)
    (h : ∀ v ∈ I, V X R d (fun u => F u v)) :
    V X R d (fun u => Concrete.mean I (F u)) := by
  have sum (s : Finset Lattice) (sub : s ⊆ I) (i : Fin 2) :
      Radial.Fits X (s.card*R^d) (fun u => (∑ v ∈ s, F u v) i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty,Nat.cast_zero,zero_mul,Finset.sum_empty]
      exact ⟨continuousAt_const,zero_bound X 8⟩
    | @insert v s hv ih =>
      simp only [Finset.sum_insert hv,Finset.card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul]
      rw [add_comm ((s.card:ℝ)*R^d)]
      exact Radial.Fits.add (h v (sub (Finset.mem_insert_self ..)) i)
        (ih ((Finset.subset_insert ..).trans sub))
  intro i
  refine ((sum I (Finset.Subset.refl I) i).scale (I.card:ℝ)⁻¹).mono ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (I.card:ℝ)⁻¹)]
  by_cases e : I.card = 0
  · simp only [e,Nat.cast_zero,inv_zero,zero_mul]; positivity
  rw [inv_mul_cancel_left₀ (by positivity : (I.card:ℝ) ≠ 0)]

def WidthOK (R c : ℝ) := (R^2)⁻¹ ≤ c ∧ 2*c ≤ R^2

lemma WidthOK.simple {c : ℝ} (hr : 2 ≤ R) (h : c ∈ Icc R⁻¹ R) : WidthOK R c := by
  have r : 1 ≤ R := by linarith
  exact ⟨(inv_anti₀ (by positivity) (le_self_pow₀ r (by decide : 2 ≠ 0))).trans h.1,
    (mul_le_mul_of_nonneg_left h.2 zero_le_two).trans
      ((mul_le_mul_of_nonneg_right hr (by linarith)).trans_eq (pow_two R).symm)⟩

lemma WidthOK.pos {c : ℝ} (h : WidthOK R c) (hr : 1 ≤ R) : 0 < c :=
  lt_of_lt_of_le (by positivity) h.1

def CapRule (R : ℝ) (d D : ℕ) := ∀ X P, V X R d P → ∀ c, WidthOK R c →
    TwoCuts X R D (fun u => cap c ‖P u‖)

lemma cap_jets (d : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop, CapRule R d D := by
  obtain ⟨D,b⟩ := radial_jets (d+d+2)
  refine ⟨D,?_⟩
  filter_upwards [b,eventually_ge_atTop (512:ℝ)] with R cut hr
  intro X P h c w
  have r : 1 ≤ R := by linarith
  have le := pow_le_pow_right₀ r (by omega : 2 ≤ d+d+2)
  have low := (inv_anti₀ (by positivity) le).trans w.1
  have t := ((cut X _ ((h.sq hr).raise r (Nat.le_succ _))).2 c (2*c) low
    (by linarith only [low]) (w.2.trans le)).1
  simpa only [cap,sqrt_sq (norm_nonneg _)] using t

lemma frob_jets (d : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ (X : Cloud) (P Q : Map → Plane), V X R d P → V X R d Q → ∀ c, WidthOK R c →
      TwoCuts X R D (fun u => cap c (frob (P u,Q u))) := by
  obtain ⟨D,b⟩ := radial_jets (d+d+2)
  refine ⟨D,?_⟩
  filter_upwards [b,eventually_ge_atTop (512:ℝ)] with R cut hr
  intro X P Q a b c w
  have r : 1 ≤ R := by linarith
  have le := pow_le_pow_right₀ r (by omega : 2 ≤ d+d+2)
  have low := (inv_anti₀ (by positivity) le).trans w.1
  exact ((cut X _ ((a.sq hr).add (b.sq hr) (by linarith))).2 c (2*c)
    low (by linarith only [low]) (w.2.trans le)).1

end Orient.Swap.Jet.OldTest
