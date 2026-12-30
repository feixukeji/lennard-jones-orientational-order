import Order.StarWindow
import Order.RadialJets

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {p : Period} {X C : Cloud} {x y z : Plane} {d e : ℕ} {f g : Fun} {R : ℝ}

lemma polynomialArg.raise (a : polynomialArg X R d f) (hr : 1 ≤ R) (h : d ≤ e) :
    polynomialArg X R e f := Radial.arg_raise hr h a

lemma polynomialArg.const (X : Cloud) {t : ℝ} (h : |t| ≤ R^d) :
    polynomialArg X R d (fun _ => t) :=
  ⟨continuousAt_const,(fixed_bound X t _).weaken h⟩

lemma polynomialArg.add (a : polynomialArg X R d f) (b : polynomialArg X R d g) (hr : 2 ≤ R) :
    polynomialArg X R (d+1) (fun u => f u + g u) := by
  refine ⟨a.1.add b.1,(a.2.add b.2).weaken ?_⟩
  rw [pow_succ,← mul_two]
  exact mul_le_mul_of_nonneg_left hr a.2.nonneg

lemma polynomialArg.neg (a : polynomialArg X R d f) :
    polynomialArg X R d (fun u => -f u) := ⟨a.1.neg,a.2.neg⟩

lemma polynomialArg.sub (a : polynomialArg X R d f) (b : polynomialArg X R d g) (hr : 2 ≤ R) :
    polynomialArg X R (d+1) (fun u => f u-g u) := by
  simpa only [sub_eq_add_neg] using a.add b.neg hr

lemma polynomialArg.mul (a : polynomialArg X R d f) (b : polynomialArg X R e g) (hr : 512 ≤ R) :
    polynomialArg X R (d+e+1) (fun u => f u*g u) := by
  refine ⟨a.1.mul b.1,(a.2.mul b.2).weaken ?_⟩
  rw [pow_succ R (d+e),pow_add,mul_comm ((2:ℝ)^8)]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg a.2.nonneg b.2.nonneg)

lemma polynomialArg.div (a : polynomialArg X R d f) {c : ℝ} (h : |c⁻¹| ≤ R^e) (hr : 512 ≤ R) :
    polynomialArg X R (d+e+1) (fun u => f u/c) := by
  simpa only [div_eq_mul_inv] using a.mul (.const X h) hr

lemma shiftSite_coord (p : Period) (C X : Cloud) (hr : 1 ≤ R)
    (h : ‖y-x‖ ≤ R^d) (i : Fin 2) :
    polynomialArg X R d (fun u => (shiftSite p C u y-x) i) := by
  by_cases hy : p.wrap y ∈ C.image Prod.fst
  · let A := y-x-p.wrap y
    have e (u : Map) : shiftSite p C u y-x = A+u (p.wrap y) := by
      rw [shiftSite,liftMotion,mobile,ite_eq_left hy]
      unfold A
      abel
    simp_rw [e]
    exact affine_coordinate_jets hr X A (p.wrap y) (by simpa [A] using h) _
  have e (u : Map) : shiftSite p C u y-x = y-x := by simp [shiftSite,liftMotion,mobile,hy]
  simp_rw [e]
  exact .const X ((PiLp.norm_apply_le _ _).trans h)

lemma shiftSite_diff (p : Period) (C X : Cloud) (hr : 2 ≤ R)
    (h : ‖y-x‖ ≤ R^d) (i : Fin 2) :
    polynomialArg X R (d+1) (fun u => (shiftSite p C u y-shiftSite p C u x) i) := by
  have r : 1 ≤ R := by linarith
  have b := (shiftSite_coord p C X r h i).sub
    (shiftSite_coord (x := x) (y := x) p C X r (by simpa only [sub_self,norm_zero]
      using (show 0 ≤ R^d by positivity)) i) hr
  simpa only [← PiLp.sub_apply,sub_sub_sub_cancel_right] using b

lemma shiftSite_sq (p : Period) (C X : Cloud) (hr : 512 ≤ R)
    (h : ‖y-x‖ ≤ R^d) :
    polynomialArg X R (d+1+(d+1)+1) (fun u => ‖shiftSite p C u y-shiftSite p C u x‖^2) :=
  plane_norm_sq_jets hr ((shiftSite_cont ..).sub (shiftSite_cont ..)).continuousAt
    fun i => (shiftSite_diff p C X (by linarith) h i).2

lemma shiftSite_cross (p : Period) (C X : Cloud) (hr : 512 ≤ R)
    (h : ‖y-x‖ ≤ R^d) (k : ‖z-x‖ ≤ R^d) :
    polynomialArg X R (d+1+(d+1)+1+1) (fun u =>
      Local.cross (shiftSite p C u y-shiftSite p C u x) (shiftSite p C u z-shiftSite p C u x)) := by
  have a := shiftSite_diff p C X (by linarith : 2 ≤ R) h
  have b := shiftSite_diff p C X (by linarith : 2 ≤ R) k
  exact ((a 0).mul (b 1) hr).sub ((a 1).mul (b 0) hr) (by linarith)

lemma cuts_mul (d e : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop, ∀ (X : Cloud) (g h : Fun),
    TwoCuts X R d g → TwoCuts X R e h → TwoCuts X R D (fun u => g u * h u) := by
  obtain ⟨D,c⟩ := both_jets (max d e) 1
  refine ⟨D,?_⟩
  filter_upwards [c,eventually_ge_atTop (2:ℝ)] with R prod hr
  intro X g h a b
  let f := fun i : Fin 2 => if i = 0 then g else h
  have all (i : Fin 2) (_ : i ∈ Finset.univ) : TwoCuts X R (max d e) (f i) := by
    unfold f
    split
    · exact a.raise (by linarith) (le_max_left ..)
    exact b.raise (by linarith) (le_max_right ..)
  simpa [f,Fin.prod_univ_two] using prod Finset.univ X f (by simpa using hr) all

lemma large_radius (w : Window) {P : ℝ → Prop} (h : ∀ᶠ R : ℝ in atTop, P R) :
    ∀ᶠ a in table w, Numeric a → ∀ j, P (a.R j) := by
  obtain ⟨M,m⟩ := eventually_atTop.mp h
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => .of_forall fun _ => ?_
  exact (eventually_ge_atTop M).mono fun _ le _ _ num j => m _ (le.trans (radius_ge num j))

end Orient.Swap.Jet
