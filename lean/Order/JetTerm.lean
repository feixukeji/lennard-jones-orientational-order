import Order.JetCarry
import Orient.Swap.Loc.Hard

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

def patternWeight (a : Params) (j : ℕ) (p : Period) (z : Plane) (l : ℝ) (o : Bool)
    (Y : Cloud) (F : Patch) :=
  let V := patch (a.R j) o
  let lo := if o then a.τ/2 else a.τ/10
  let hi := if o then a.τ else a.τ/8
  (∏ v ∈ V.filter (· ∈ band a j), cap (K₀ a*a.R j) ‖F v-z‖) *
    ∏ v ∈ V, Concrete.star (support p Y) l lo hi 1.3 (F v) (fun i => F (v+eu i))

lemma chart_term (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (ν : Channel)
    (A : Cloud) (o : Bool) (F : Patch) :
    chartTerm a l j p ν A o F =
      patternWeight a j p ν.1 (l j) o (ν.2.1 ∪ A) F *
        if o then regularity a j F (motion (a.R j) (l j) p ν) * detect a j (l j) p ν (ν.2.1 ∪ A)
        else 1 := by
  cases o <;> rfl

private lemma patch_size {R : ℕ} (hr : 512 ≤ R) (o : Bool) :
    (patch R o).card ≤ R^3 := by
  refine (Finset.card_filter_le ..).trans ?_
  rw [Concrete.box,Finset.card_product,Int.card_Icc]
  calc
    _ ≤ 15*R*(15*R) := Nat.mul_le_mul (by omega) (by omega)
    _ = R^2*225 := by ring
    _ ≤ R^3 := by rw [pow_succ R 2]; gcongr; omega

private lemma thresholds (w : Window) :
    ∀ᶠ a in table w, 40*K₀ a ≤ a.β ∧ 40*a.τ⁻¹ ≤ a.β ∧ a.η⁻¹ ≤ a.β := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun η _ _ _ _ _ _ => .of_forall fun x => ?_
  filter_upwards [eventually_ge_atTop (40*(30*(1+Gen.spacing w.m w.n))),
    eventually_ge_atTop (40*((x 7)⁻¹)⁻¹),eventually_ge_atTop η⁻¹] with β b c d
  exact fun _ _ => ⟨b,c,d⟩

theorem pattern_jets (w : Window) :
    ∃ d : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → ∀ U j, (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L → ∀ (z : Plane) (Y M : Cloud),
    separated p a.η Y → (∀ y ∈ Y, y.1 ∈ p.domain) → ∀ o (F : Patch),
    let I := extend (patch (a.R j) o)
    (∀ i ∈ I, F i ∈ support p Y ∧ ‖F i-z‖ ≤ 40*K₀ a*a.R j) →
    ∀ X : Cloud, RelativeCut X (a.R j) d (fun u =>
      patternWeight a j p z ((run a U).spacing j) o (Run.move p (mobile M u) Y)
        (carry p I (mobile M u) F)) := by
  obtain ⟨d,stars⟩ := star_jets w 1
  obtain ⟨e,radial⟩ := radial_jets 5
  obtain ⟨s,sites⟩ := prod_jets d 3
  obtain ⟨c,caps⟩ := prod_jets e 3
  refine ⟨8+c+s,?_⟩
  filter_upwards [stars,large_radius w (radial.and (sites.and (caps.and
    (eventually_ge_atTop (512:ℝ))))),thresholds w,spacing_gap w,test_scale w]
    with a star' large scales spacing tests'
  intro num v U j sp p hp z Y M sep dom o F I h X
  let R := (a.R j:ℝ)
  let l := (run a U).spacing j
  let lo := if o then a.τ/2 else a.τ/10
  let hi := if o then a.τ else a.τ/8
  let V := patch (a.R j) o
  let Q := fun u => carry p I (mobile M u) F
  let S := fun u => support p (Run.move p (mobile M u) Y)
  obtain ⟨rad,prods,cap',hr⟩ := large num j
  change 512 ≤ R at hr
  have rp : 1 ≤ R := by linarith
  have δ := v.2.2.1
  have τ := tests'.τ.1
  have t : (R^1)⁻¹ ≤ a.τ/40 := by
    rw [pow_one,inv_le_comm₀ (by positivity) (by positivity),inv_div,div_eq_mul_inv]
    exact scales.2.1.trans (radius_ge num j)
  have lq : (R^1)⁻¹ ≤ l := by
    have gap : 4*a.η ≤ l := spacing _ (sp.1 _ le_rfl).1
    rw [pow_one]
    exact (inv_le_comm₀ (by positivity) (by linarith : 0 < l)).mpr
      ((inv_anti₀ δ (by linarith : a.η ≤ l)).trans (scales.2.2.trans (radius_ge num j)))
  have big : 40*K₀ a ≤ R := scales.1.trans (radius_ge num j)
  have lk : l ≤ K₀ a := (spacing_range v sp le_rfl).2
  have K := K_large a
  have all := star' num v j p hp Y sep dom l lo hi 1.3 lq lk
    (by rw [pow_one]; change l ≤ R; linarith)
    (by unfold lo; split <;> linarith) (by unfold hi lo; split <;> linarith)
    (by unfold hi; split <;> linarith [tests'.τ.2]) (by norm_num)
  have n : V.card ≤ (a.R j)^3 := patch_size (by unfold R at hr; exact_mod_cast hr) _
  have ht (i) (m : i ∈ I) (u : Map) : Q u i = shiftSite p M u (F i) := ite_eq_left m
  let L := fun i u => Concrete.star (S u) l lo hi 1.3 (Q u i) (fun k => Q u (i+eu k))
  have tested : RelativeCut X R s (fun u => ∏ i ∈ V, L i u) := by
    refine prods V X L (by exact_mod_cast n) ?_
    intro i m
    have mi : i ∈ I := Finset.mem_union_left _ m
    refine (all (F i) (h i mi).1 (fun k => F (i+eu k))
      (fun k => (h _ (spoke_mem m k)).1) M X).1.congr (.of_forall fun u => ?_)
    have q : (fun k => Q u (i+eu k)) = shiftSite p M u ∘ (fun k => F (i+eu k)) :=
      funext fun k => ht _ (spoke_mem m k) u
    unfold L
    rw [q,ht i mi u]
    rfl
  let J := V.filter (· ∈ band a j)
  let H := fun i u => cap (K₀ a*R) ‖Q u i-z‖
  have bounded : RelativeCut X R c (fun u => ∏ i ∈ J, H i u) := by
    have card : J.card ≤ (a.R j)^3 := (Finset.card_filter_le ..).trans n
    refine cap' J X H (by exact_mod_cast card) ?_
    intro i m
    have mi : i ∈ I := Finset.mem_union_left _ (Finset.mem_filter.mp m).1
    have near : ‖F i-z‖ ≤ R^2 :=
      (h i mi).2.trans ((mul_le_mul_of_nonneg_right big (zero_le_one.trans rp)).trans_eq
        (pow_two R).symm)
    have e := plane_norm_sq_jets hr
      (((shiftSite_cont p M (F i)).sub (continuous_const (y := z))).continuousAt)
      (fun b => (shiftSite_coord p M X rp near b).2)
    have low : (R^5)⁻¹ ≤ K₀ a*R :=
      (inv_le_one_of_one_le₀ (one_le_pow₀ rp)).trans (one_le_mul_of_one_le_of_one_le K rp)
    have high : 2*(K₀ a*R) ≤ R^5 := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (by linarith : 2*K₀ a ≤ R)
        (zero_le_one.trans rp)).trans ((pow_two R).symm.le.trans (pow_le_pow_right₀ rp (by decide)))
    have gate := ((rad X _ e).2 _ _ low (by linarith) high).1.1
    refine gate.congr (.of_forall fun u => ?_)
    simp only [H,cap,ht i mi u,Pi.sub_apply,Real.sqrt_sq (norm_nonneg _)]
  exact bounded.mul (by linarith) tested

end Orient.Swap.Jet
