import Order.Cyclic
import Orient.Periodic
import SunHu.Strain

/-! The cyclic and positive-turn conventions give the same maximum error
and the same sixth moment. The comparison of infima uses the cyclic test
only at tolerances below the original cutoff. -/
noncomputable section
open MeasureTheory LJ LJ.Local Filter Topology
open scoped Classical
namespace Orient

lemma mu_eq (p : SunHu.Powers) {t : ℝ} (ht : 0 < t) :
    Exp.muT p.m p.n t = p.chem t := by
  have e : Exp.eT p.m p.n = p.lat := by
    funext u
    rw [Exp.eT,SunHu.Powers.lat,mul_div_assoc]
    rfl
  rw [Exp.muT,Exp.gT,e,(p.lat_deriv ht).deriv]
  rfl

lemma spacing_eq (p : SunHu.Powers) {t : ℝ} (ht : 1 < t) :
    p.spacing (Exp.muT p.m p.n t) = Exp.ell p.m p.n t := by
  rw [mu_eq p (zero_lt_one.trans ht)]
  have hl : p.e < p.chem t := by
    rw [← p.chem_one]
    exact p.chem_strict (by simp) ht.le ht
  have h := p.reference_spec hl
  have he := p.chem_strict.injOn h.1.le ht.le h.2
  rw [SunHu.Powers.spacing,he,SunHu.Powers.ell,Exp.ell,one_div]
  rfl

lemma particle_count : SunHu.N = N 0 := by
  rw [N,tr_zero]
  exact funext SunHu.N_eq

variable {ℓ q : ℝ}

lemma tolerance_nonnegative {S : Set Plane} {x : Plane} (h : Good ℓ q S x) : 0 ≤ q := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  exact (abs_nonneg _).trans (h 0).1

lemma least_tolerance (hl : 0 < ℓ) (hq : q ≤ 1/100) (S : Config) (x : Plane)
    (h : Good ℓ q S.val x) :
    IsLeast {u : ℝ | Good ℓ u S.val x} (SunHu.delta ℓ q (S.shift (-x))) := by
  let T := S.shift (-x)
  let d := SunHu.delta ℓ q T
  have hh := (cyclic_iff hl hq S x h.1).mp h
  have hd : d ≤ q := (SunHu.delta_cut (tolerance_nonnegative h) T).mpr (.inr hh)
  constructor
  · apply (cyclic_iff hl (hd.trans hq) S x h.1).mpr
    exact ((SunHu.delta_cut (SunHu.delta_nn ℓ q T) T).mp le_rfl).resolve_left (not_not.mpr hh)
  · intro u hu
    by_cases he : q ≤ u
    · exact hd.trans he
    exact (SunHu.delta_cut (tolerance_nonnegative hu) T).mpr
      (.inr ((cyclic_iff hl ((not_le.mp he).le.trans hq) S x h.1).mp hu))

lemma error_eq (hl : 0 < ℓ) (hq : q ≤ 1/100) (S : Config) :
    errorSq ℓ q S = SunHu.strain ℓ q S := by
  let F (x : Plane) := if Good ℓ q S.val x then (sInf {u : ℝ | Good ℓ u S.val x})^2 else 0
  let W := SunHu.tile 1
  change (∑' x : S.val, W.carrier.indicator F x.val) = _
  rw [tsum_subtype S.val (W.carrier.indicator F),
    tsum_eq_sum (s := W.points S) (by
      intro x hx
      by_cases h : x ∈ S.val
      · rw [Set.indicator_of_mem h]
        exact Set.indicator_of_notMem (fun hx' => hx ((W.mem_points _ _).mpr ⟨h,hx'⟩)) _
      · exact Set.indicator_of_notMem h _)]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hs,hw⟩ := (W.mem_points _ _).mp hx
  rw [Set.indicator_of_mem hs,Set.indicator_of_mem hw]
  unfold F
  split
  · next h => rw [(least_tolerance hl hq S x h).csInf_eq]
  · next h =>
    rw [SunHu.delta, ite_eq_right (mt (cyclic_iff hl hq S x hs).mpr h),zero_pow (by decide : 2 ≠ 0)]

lemma bond_eq (x : Plane) : bond x = SunHu.sixth x := by
  have hx : ‖toC x‖ = ‖x‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [norm_sq_coord, Complex.sq_norm, Complex.normSq_apply]
    simp [toC,pow_two]
  rw [SunHu.sixth,SunHu.unitBond,hx]
  rfl

lemma mark_eq (hl : 0 < ℓ) (hq : q ≤ 1/100) (S : Config) (x : Plane) (hx : x ∈ S.val) :
    mark ℓ q S.val x = SunHu.b ℓ q S x := by
  let W := SunHu.ringWindow ℓ
  let T := S.shift (-x)
  let E : S.val ≃ T.val := Equiv.Set.image _ S.val (add_left_injective (-x))
  have e (y : S.val) : near ℓ x y.val ↔ (E y).val ∈ W.carrier := by
    change near ℓ x y.val ↔ y.val - x ∈ Metric.closedBall 0 (1.3 * ℓ) \ ({0} : Set Plane)
    rw [Set.mem_sdiff,mem_closedBall_zero_iff,Set.mem_singleton_iff,sub_eq_zero,
      show (1.3 : ℝ) = 13/10 by norm_num,near]
    exact and_comm
  rw [mark,SunHu.b,SunHu.starMark,← show SunHu.good ℓ q T =
    SunHu.regular ℓ q (W.points T) from rfl,← cyclic_iff hl hq S x hx]
  split
  · congr 1
    calc
      _ = ∑' y : T.val, W.carrier.indicator SunHu.sixth y.val := by
        rw [← E.tsum_eq]
        exact tsum_congr fun y => by
          rw [e,bond_eq,Set.indicator]
          rfl
      _ = _ := by
        rw [tsum_subtype T.val (W.carrier.indicator SunHu.sixth),
          tsum_eq_sum (s := W.points T) (by
            intro y hy
            by_cases h : y ∈ T.val
            · rw [Set.indicator_of_mem h]
              exact Set.indicator_of_notMem (fun a => hy ((W.mem_points _ _).mpr ⟨h,a⟩)) _
            · exact Set.indicator_of_notMem h _)]
        apply Finset.sum_congr rfl
        intro y hy
        obtain ⟨a,b⟩ := (W.mem_points _ _).mp hy
        rw [Set.indicator_of_mem a,Set.indicator_of_mem b]
  · rfl

end Orient
