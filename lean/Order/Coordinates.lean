import Orient.Records
import Orient.PerLim.Energy

open LJ LJ.Local
noncomputable section
namespace Orient

/-- Positions in the nonrotated triangular period, in units of the spacing. -/
def coordinates (p : Period) (ℓ : ℝ) (Y : Cloud) (i : Y) : Plane :=
  ℓ⁻¹ • (rotP p.angle).symm i.val.1

private lemma physical_norm {ℓ M : ℝ} {p : Period} {Y : Cloud}
    (hl : 0 < ℓ) (hp : p.L = M * ℓ) (i j : Y) (d : ℤ × ℤ) :
    ℓ * ‖coordinates p ℓ Y i - coordinates p ℓ Y j + triPoint M d‖ =
      ‖i.val.1 - j.val.1 + p.shift d‖ := by
  have e : (rotP p.angle).symm (i.val.1 - j.val.1 + p.shift d) =
      ℓ • (coordinates p ℓ Y i - coordinates p ℓ Y j + triPoint M d) := by
    rw [map_add, map_sub, Period.shift, LinearIsometryEquiv.symm_apply_apply,
      smul_add, smul_sub, coordinates, coordinates, smul_inv_smul₀ hl.ne',
      smul_inv_smul₀ hl.ne', triPoint_smul p.L, triPoint_smul M, smul_smul, hp, mul_comm M ℓ]
  rw [← (rotP p.angle).symm.norm_map (i.val.1 - j.val.1 + p.shift d), e,
    norm_smul, Real.norm_of_nonneg hl.le]

private lemma physical_shift_sep {p : Period} {η : ℝ} {Y : Cloud}
    (sep : separated p η Y) {i j : Y} (hne : i ≠ j) (d : ℤ × ℤ) :
    η < ‖i.val.1 - j.val.1 + p.shift d‖ := by
  refine (sep _ i.property _ j.property (fun h => hne (Subtype.ext h))).trans_le ?_
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ d

theorem physical_energy {m n ℓ M η : ℝ} {p : Period} {Y : Cloud}
    (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (hp : p.L = M * ℓ) (hL : 4 < p.L)
    (hη : 0 < η) (sep : separated p η Y) (dom : ∀ i ∈ Y, i.1 ∈ p.domain) :
    p.energy m n (points Y) =
      1/2 * ∑ i : Y, ∑ j : Y, ∑' d : ℤ × ℤ,
        Gen.V m n (ℓ * ‖coordinates p ℓ Y i - coordinates p ℓ Y j + triPoint M d‖) := by
  let f (i : Y) : p.central (points Y) :=
    ⟨i.val.1, ⟨i.val, i.property, rfl⟩, dom _ i.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      by_contra hne
      have hs := physical_shift_sep sep hne 0
      rw [show i.val.1 = j.val.1 from congrArg Subtype.val h, sub_self, p.shift_zero,
        zero_add, norm_zero] at hs
      exact hη.not_ge hs.le
    · intro x
      obtain ⟨i, hi, e⟩ := x.property.1
      exact ⟨⟨i, hi⟩, Subtype.ext e⟩
  let e := Equiv.ofBijective f bij
  -- Negate the image index because the field subtracts the translated point.
  let E := (e.prodCongr (Equiv.neg (ℤ × ℤ))).trans (p.latticeEquiv (points Y))
  rw [p.energy_eq hn hm, Period.interaction, ← e.tsum_eq, tsum_fintype]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := (Exp.summable_iff hn hm _ (e i).val).mpr (p.lift_nb hL (points Y) hn _)
  unfold Exp.wx
  rw [← E.tsum_eq]
  refine (hs.comp_injective E.injective).tsum_prod.trans ?_
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => tsum_congr fun d => ?_
  change Gen.V m n (dist i.val.1 (j.val.1 + p.shift (-d))) = _
  rw [dist_eq_norm, p.shift_neg, sub_add_eq_sub_sub, sub_neg_eq_add, physical_norm hl hp]

theorem physical_sep {ℓ M η r : ℝ} {p : Period} {Y : Cloud}
    (hl : 0 < ℓ) (hp : p.L = M * ℓ) (hrM : r < M) (hrη : r * ℓ ≤ η)
    (sep : separated p η Y) :
    let x := fun a : Y × (ℤ × ℤ) => coordinates p ℓ Y a.1 + triPoint M a.2
    ∀ i j, i ≠ j → r < dist (x i) (x j) := by
  rintro x ⟨i, v⟩ ⟨j, w⟩ hne
  apply (mul_lt_mul_iff_right₀ hl).mp
  dsimp only [x]
  rw [mul_comm ℓ r, dist_eq_norm, add_sub_add_comm, triPoint_sub, physical_norm hl hp]
  by_cases hij : i = j
  · subst j
    have hvw : v ≠ w := fun h => hne (Prod.ext rfl h)
    rw [sub_self, zero_add]
    refine lt_of_lt_of_le ?_ (p.shift_lower (sub_ne_zero.mpr hvw))
    rw [hp]
    exact mul_lt_mul_of_pos_right hrM hl
  · exact hrη.trans_lt (physical_shift_sep sep hij (v - w))

end Orient
