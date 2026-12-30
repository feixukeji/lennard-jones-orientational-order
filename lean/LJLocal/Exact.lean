import LJLocal.Count
import LJLocal.Torus

/-!
# Theorem 1.4 and the lower bound of Theorem 1.5 with the constants of the paper

Everything is for `(12,6)`, and unconditional.
-/

open scoped ENNReal

namespace LJ.Local

open LJ
open OAI.SharpPlanar (firstShell)

/-! ### Free configurations -/

/-- A free configuration: trivial group, all labels are representatives. -/
def freeConf {κ : Type} (x : κ → Plane) (hx : Function.Injective x) :
    Conf (⊥ : Subgroup (Equiv.Perm κ)) κ where
  y := x
  inj := hx
  tr _ := 0
  equi g k := by rw [Subsingleton.elim g 1, one_smul, add_zero]
  rep := Set.univ
  uniq _ := ⟨1, Set.mem_univ _, fun _ _ => Subsingleton.elim _ _⟩

variable {N : ℕ}

lemma cnt_free (x : Fin N → Plane) (hx : Function.Injective x) (P : Fin N → Prop)
    [DecidablePred P] :
    (freeConf x hx).cnt {i | P i} = ((Finset.univ.filter P).card : ℝ≥0∞) := by
  calc (freeConf x hx).cnt {i | P i}
      = ∑' i : (Set.univ : Set (Fin N)), (if P i.1 then (1 : ℝ≥0∞) else 0) :=
        tsum_congr fun i => by
          by_cases h : P i.1
          · rw [if_pos h]; exact if_pos h
          · rw [if_neg h]; exact if_neg h
    _ = _ := by
        rw [tsum_univ fun i : Fin N => if P i then (1 : ℝ≥0∞) else 0, tsum_fintype,
          Finset.sum_boole]

lemma GE_free (D : AuxData) (x : Fin N → Plane) (hx : Function.Injective x) (i : Fin N) :
    GE D (freeConf x hx) i = Gf D x i := tsum_fintype _

lemma phiE_free (D : AuxData) (x : Fin N → Plane) (hx : Function.Injective x) (i : Fin N) :
    phiE D (freeConf x hx) i = ENNReal.ofReal (phi D x i) := by
  classical
  unfold phiE phi
  rw [ENNReal.ofReal_sum_of_nonneg fun j hj => term_nonneg D hx (Finset.ne_of_mem_erase hj).symm,
    tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
  exact Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)

/-- The analytic input for free configurations. -/
noncomputable def freeSys (D : AuxData) (x : Fin N → Plane) (hx : Function.Injective x) :
    ExcessSys D (freeConf x hx) (excess x) where
  Psi := Psi D x
  Psi_nonneg := Psi_nonneg D x
  excess_nonneg := excess_nonneg D hx
  summ _ := Summable.of_finite
  ident := by
    change ∑' i : (Set.univ : Set (Fin N)), phiE D (freeConf x hx) i.1 + _ ≤ _
    rw [tsum_univ fun i : Fin N => phiE D (freeConf x hx) i, tsum_fintype,
      Finset.sum_congr rfl fun i _ => phiE_free D x hx i,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ => phi_nonneg D hx i,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => phi_nonneg D hx i) (Psi_nonneg D x),
      excess_identity]
  sieve S Λ hΛ h := by
    have h1 := large_sieve D x (S.map (Function.Embedding.subtype _)) hΛ (fun i hi => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      refine h j hj _ fun k hk => ?_
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hk
      exact ⟨1, l, hl, (one_smul _ _).symm⟩)
    rw [Finset.sum_map] at h1
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
    rw [GE_free]; rfl

lemma real_of_cnt {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : (n : ℝ≥0∞) ≤ ENNReal.ofReal t) :
    (n : ℝ) ≤ t := by
  rw [← ENNReal.ofReal_natCast] at h
  exact (ENNReal.ofReal_le_ofReal_iff ht).mp h

/-- Theorem 1.4 for `(12,6)`, free configurations. -/
theorem localOrderExplicit : LocalOrderExplicit := by
  classical
  obtain ⟨D⟩ := exists_localData
  intro R ε hR hε hεa N x hx
  have h : (freeConf x hx).cnt {i | ¬ Good R ε x i} ≤ _ :=
    cnt_defective (freeSys D.toAuxData x hx) hR hε hεa
  rw [cnt_free x hx fun i => ¬ Good R ε x i] at h
  have h2 := real_of_cnt (mul_nonneg (Creg_pos R ε).le (excess_nonneg D.toAuxData hx)) h
  refine le_trans (le_of_eq ?_) h2
  unfold nBad
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Theorem 1.4 for `(12,6)`, periodic configurations. -/
theorem localOrderPeriodicExplicit : LocalOrderPeriodicExplicit := by
  intro R ε hR hε hεa N b1 b2 hdet x hx
  exact periodic_of_free (Creg_pos R ε) (localOrderExplicit R ε hR hε hεa) hdet x hx

open Classical in
/-- Lemma 7.4 for `(12,6)`, free configurations. -/
theorem card_nonhexagonal_le (x : Fin N → Plane) (hx : Function.Injective x) :
    ((Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) x i).card : ℝ) ≤ 4.01e7 * excess x := by
  obtain ⟨D⟩ := exists_localData
  have h : (freeConf x hx).cnt {i | ¬ Hexagonal (1 / 50) x i} ≤ _ :=
    cnt_nonhex (freeSys D.toAuxData x hx)
  rw [cnt_free x hx fun i => ¬ Hexagonal (1 / 50) x i] at h
  exact real_of_cnt (mul_nonneg (by norm_num) (excess_nonneg D.toAuxData hx)) h

/-! ### Walking (Lemma 8.1) -/

lemma eu_surj : ∀ p ∈ firstShell, ∃ k, eu k = p := by decide

lemma HexAt.near_frame {κ : Type*} {y : κ → Plane} {i : κ} {ν : Fin 6 → κ}
    (h : HexAt (1 / 50) y i ν) : ∃ Q : Plane ≃ₗᵢ[ℝ] Plane, ∀ k,
      ‖y (ν k) - y i - Q (ev (eu k))‖ ≤ 1 / 12 * aLJ := by
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  set g := y (ν 0) - y i with hg
  have hlen := h.len 0
  rw [← hg] at hlen
  obtain ⟨l1, l2⟩ := abs_le.mp hlen
  have b1 : 98 / 100 * aLJ ≤ ‖g‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow]; linarith
  have b2 : ‖g‖ ≤ 1011 / 1000 * aLJ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]; linarith
  have b3 : 989 / 1000 * aLJ ≤ ‖g‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow]; linarith
  have hg0 : 0 < ‖g‖ := lt_of_lt_of_le (by positivity) b1
  obtain ⟨Q, hQ⟩ := exists_frame hg0
  refine ⟨Q, fun k => ?_⟩
  have h1 := h.approx le_rfl k
  rw [← hg, ← lat_eu] at h1
  have a3 : (if (k : ℕ) ≤ 3 then ((k : ℕ) : ℝ) else 6 - ((k : ℕ) : ℝ)) ≤ 3 := by
    fin_cases k <;> norm_num
  have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 6 / 5 * (1 / 50) * aLJ by positivity)
  have h2 : ‖lat g (eu k) - Q (ev (eu k))‖ ≤ 11 / 1000 * aLJ := by
    have e : lat g (eu k) - Q (ev (eu k)) = ((‖g‖ - aLJ) / aLJ) • Q (ev (eu k)) := by
      rw [hQ, sub_div, div_self ha.ne', sub_smul, one_smul]
    have hmem : ∀ k, eu k ∈ firstShell := by decide
    rw [e, norm_smul, Q.norm_map, norm_ev_unit (hmem k), Real.norm_eq_abs, abs_div,
      abs_of_pos ha, div_mul_cancel₀ _ ha.ne', abs_le]
    constructor <;> linarith
  have e : y (ν k) - y i - Q (ev (eu k)) =
      (y (ν k) - y i - lat g (eu k)) + (lat g (eu k) - Q (ev (eu k))) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- A hexagonal point has a neighbour in each open quadrant. -/
lemma HexAt.exists_quadrant {κ : Type*} {y : κ → Plane} {i : κ} {ν : Fin 6 → κ}
    (h : HexAt (1 / 50) y i ν) {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    ∃ k, 0 < s * (y (ν k) 0 - y i 0) ∧ 0 < t * (y (ν k) 1 - y i 1) ∧
      |y (ν k) 0 - y i 0| ≤ 101 / 100 * aLJ ∧ |y (ν k) 1 - y i 1| ≤ 101 / 100 * aLJ := by
  have ha := aLJ_pos
  have s2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have t2 : t ^ 2 = 1 := by rcases ht with h | h <;> rw [h] <;> norm_num
  set r : ℝ := Real.sqrt 2 with hr
  have r2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : 0 < r := by positivity
  set v : Plane := !₂[s / r, t / r] with hv
  have hv0 : v 0 = s / r := by simp [hv]
  have hv1 : v 1 = t / r := by simp [hv]
  have hvn : ‖v‖ = 1 := by
    refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp ?_
    rw [norm_sq_coord, hv0, hv1, div_pow, div_pow, s2, t2, r2]; norm_num
  obtain ⟨Q, hQ⟩ := h.near_frame
  obtain ⟨p, hp, hin⟩ := exists_shell_inner (v := Q.symm v) (by rw [Q.symm.norm_map, hvn])
  obtain ⟨k, rfl⟩ := eu_surj p hp
  have hin' : Real.sqrt 3 / 2 * aLJ ≤ inner ℝ (Q (ev (eu k))) v := by
    have := Q.inner_map_map (ev (eu k)) (Q.symm v)
    rw [Q.apply_symm_apply] at this
    rw [this]; exact hin
  set w := y (ν k) - y i with hw
  have h1 : inner ℝ (Q (ev (eu k))) v - 1 / 12 * aLJ ≤ inner ℝ w v := by
    have h2 := abs_real_inner_le_norm (w - Q (ev (eu k))) v
    rw [hvn, mul_one, inner_sub_left] at h2
    linarith [(abs_le.mp (h2.trans (hQ k))).1]
  have h2 : inner ℝ w v = (s * w 0 + t * w 1) / r := by
    rw [inner_coord, hv0, hv1]; ring
  have h3 : (173 : ℝ) / 100 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h4 : (141 : ℝ) / 100 ≤ r := Real.le_sqrt_of_sq_le (by norm_num)
  have h5 : 11 / 10 * aLJ ≤ s * w 0 + t * w 1 := by
    have h6 : 781 / 1000 * aLJ ≤ inner ℝ w v := by
      have := mul_le_mul_of_nonneg_right h3 ha.le
      linarith
    rw [h2, le_div_iff₀ r0] at h6
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 781 / 1000 * aLJ by positivity)
    linarith
  have hnorm := h.norm_le le_rfl k
  have c0 : |w 0| ≤ 101 / 100 * aLJ := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le w 0).trans hnorm
  have c1 : |w 1| ≤ 101 / 100 * aLJ := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le w 1).trans hnorm
  have d0' : s * w 0 ≤ 101 / 100 * aLJ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    rcases hs with h | h <;> rw [h] <;> simpa using c0
  have d1' : t * w 1 ≤ 101 / 100 * aLJ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    rcases ht with h | h <;> rw [h] <;> simpa using c1
  have e0 : w 0 = y (ν k) 0 - y i 0 := by simp [hw]
  have e1 : w 1 = y (ν k) 1 - y i 1 := by simp [hw]
  have f0 : 0 < s * w 0 := by linarith
  have f1 : 0 < t * w 1 := by linarith
  exact ⟨k, e0 ▸ f0, e1 ▸ f1, e0 ▸ c0, e1 ▸ c1⟩

lemma walk_exact {ι : Type*} [Fintype ι] (y : ι → Plane)
    (α β : Fin 2) (hαβ : (α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0)) (i : ι) :
    ∃ j, ¬ Hexagonal (1 / 50) y j ∧ |y j α - y i α| ≤ 101 / 100 * aLJ := by
  classical
  have ha := aLJ_pos
  have main : ∀ n : ℕ, ∀ k : ι, (Finset.univ.filter fun m => y k β < y m β).card = n →
      |y k α - y i α| ≤ 101 / 100 * aLJ →
      ∃ j, ¬ Hexagonal (1 / 50) y j ∧ |y j α - y i α| ≤ 101 / 100 * aLJ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hn hk
      by_cases hex : Hexagonal (1 / 50) y k
      swap
      · exact ⟨k, hex, hk⟩
      obtain ⟨ν, h⟩ := hex
      obtain ⟨s, hs, hsk⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * (y k α - y i α) ≤ 0 := by
        rcases le_total (y k α - y i α) 0 with c | c
        · exact ⟨1, Or.inl rfl, by linarith⟩
        · exact ⟨-1, Or.inr rfl, by linarith⟩
      have hstep : ∃ p, 0 < s * (y (ν p) α - y k α) ∧
          0 < y (ν p) β - y k β ∧ |y (ν p) α - y k α| ≤ 101 / 100 * aLJ := by
        rcases hαβ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨p, a1, a2, a3, _⟩ := h.exists_quadrant hs (Or.inl rfl : (1:ℝ) = 1 ∨ _)
          exact ⟨p, a1, by simpa using a2, a3⟩
        · obtain ⟨p, a1, a2, _, a4⟩ := h.exists_quadrant (Or.inl rfl : (1:ℝ) = 1 ∨ _) hs
          exact ⟨p, a2, by simpa using a1, a4⟩
      obtain ⟨p, b1, b2, b3⟩ := hstep
      have hk' : |y (ν p) α - y i α| ≤ 101 / 100 * aLJ := by
        have hb := abs_le.mp b3
        have hk2 := abs_le.mp hk
        rw [abs_le]
        rcases hs with rfl | rfl
        · rw [one_mul] at b1 hsk
          constructor <;> linarith [hb.1, hb.2, hk2.1, hk2.2]
        · rw [neg_one_mul] at b1 hsk
          constructor <;> linarith [hb.1, hb.2, hk2.1, hk2.2]
      refine ih _ ?_ (ν p) rfl hk'
      rw [← hn]
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨ν p, ?_, ?_⟩
        · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by linarith⟩
        · rw [Finset.mem_filter]; exact fun c => lt_irrefl _ c.2
      · intro m hm
        rw [Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, by linarith [hm.2]⟩
  refine main _ i rfl ?_
  rw [sub_self, abs_zero]
  positivity

/-- A square of side `2.02 a` holds at most nine points at mutual distances `≥ d₀`. -/
lemma card_le_nine {ι : Type*} (T : Finset ι) (y : ι → Plane) (hT : Sep d0 y T) (w : Plane)
    (h0 : ∀ i ∈ T, |y i 0 - w 0| ≤ 101 / 100 * aLJ)
    (h1 : ∀ i ∈ T, |y i 1 - w 1| ≤ 101 / 100 * aLJ) : T.card ≤ 9 := by
  classical
  have ha := aLJ_pos
  set h : ℝ := 68 / 100 * aLJ with hh
  have hh0 : 0 < h := by positivity
  set c : Plane := w - !₂[101 / 100 * aLJ, 101 / 100 * aLJ] with hc
  have c0 : c 0 = w 0 - 101 / 100 * aLJ := by simp [hc]
  have c1 : c 1 = w 1 - 101 / 100 * aLJ := by simp [hc]
  have hcell : ∀ t : ℝ, 0 ≤ t → t ≤ 202 / 100 * aLJ → ⌊t / h⌋ ∈ Finset.Icc (0 : ℤ) 2 := by
    intro t t0 t1
    rw [Finset.mem_Icc]
    refine ⟨Int.floor_nonneg.mpr (by positivity), ?_⟩
    have : ⌊t / h⌋ < 3 := by
      rw [Int.floor_lt, div_lt_iff₀ hh0, hh]; push_cast; linarith
    omega
  have hmaps : ∀ i ∈ T, cellIdx h (y i - c) ∈ Finset.Icc (0 : ℤ) 2 ×ˢ Finset.Icc (0 : ℤ) 2 := by
    intro i hi
    have a0 := abs_le.mp (h0 i hi)
    have a1 := abs_le.mp (h1 i hi)
    refine Finset.mem_product.mpr ⟨hcell _ ?_ ?_, hcell _ ?_ ?_⟩ <;>
      simp only [PiLp.sub_apply, c0, c1] <;> linarith [a0.1, a0.2, a1.1, a1.2]
  have hinj : Set.InjOn (fun i => cellIdx h (y i - c)) T := by
    intro i hi j hj e
    by_contra hij
    have h2 := norm_sq_lt_of_cellIdx_eq hh0 e
    rw [sub_sub_sub_cancel_right] at h2
    have h3 := d0_le_iff.mp (hT i hi j hj hij)
    have h4 : 0 < aLJ ^ 2 := by positivity
    rw [hh, mul_pow] at h2
    linarith
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa using this

open Classical in
/-- Lemma 8.1: at least `√(N/10)` points are not hexagonal. -/
lemma card_le_ten_sq (hN : 1 ≤ N) (x : Fin N → Plane) :
    (N : ℝ) ≤ 10 * ((Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) x i).card : ℝ) ^ 2 := by
  set I := Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) x i with hI
  set H := Finset.univ.filter fun i => Hexagonal (1 / 50) x i with hH
  have hmemI : ∀ j, ¬ Hexagonal (1 / 50) x j → j ∈ I := fun j h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have h01 := fun i => walk_exact x 0 1 (Or.inl ⟨rfl, rfl⟩) i
  have h10 := fun i => walk_exact x 1 0 (Or.inr ⟨rfl, rfl⟩) i
  choose yy hy hy' using h01
  choose zz hz hz' using h10
  have hfib : ∀ q ∈ I ×ˢ I, (H.filter fun i => (yy i, zz i) = q).card ≤ 9 := by
    rintro ⟨u, v⟩ _
    set T := H.filter fun i => (yy i, zz i) = (u, v) with hT
    set w : Plane := !₂[x u 0, x v 1] with hw
    have he : ∀ i ∈ T, yy i = u ∧ zz i = v := fun i hi =>
      Prod.mk.inj (Finset.mem_filter.mp hi).2
    refine card_le_nine T x (fun k _ l hl hkl => ?_) w (fun i hi => ?_) (fun i hi => ?_)
    · obtain ⟨ν, h⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
      exact d0_le_iff.mpr (h.le_dist le_rfl hkl)
    · have c0 := hy' i
      rw [(he i hi).1, abs_sub_comm] at c0
      simpa [hw] using c0
    · have c1 := hz' i
      rw [(he i hi).2, abs_sub_comm] at c1
      simpa [hw] using c1
  have hHc : H.card ≤ I.card ^ 2 * 9 := by
    have hmaps : ∀ i ∈ H, (yy i, zz i) ∈ I ×ˢ I := fun i _ =>
      Finset.mem_product.mpr ⟨hmemI _ (hy i), hmemI _ (hz i)⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [Finset.sum_const, Finset.card_product, smul_eq_mul, sq]
  have hI1 : 1 ≤ I.card := by
    have i0 : Fin N := ⟨0, hN⟩
    exact Finset.card_pos.mpr ⟨yy i0, hmemI _ (hy i0)⟩
  have hsum : H.card + I.card = N := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (fun i => Hexagonal (1 / 50) x i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have h4 : I.card ≤ I.card ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hI1
  have h5 : N ≤ 10 * I.card ^ 2 := by omega
  exact_mod_cast h5

/-- The lower bound of Theorem 1.5 for `(12,6)`: `δ(X) ≥ 7.8e-9 √N`. -/
theorem surfaceEnergyExplicit : SurfaceEnergyExplicit := by
  classical
  intro N hN x hx
  have h1 := card_le_ten_sq (by omega) x
  have h2 := card_nonhexagonal_le x hx
  set I : ℝ := ((Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) x i).card : ℝ) with hI
  have hI0 : 0 ≤ I := Nat.cast_nonneg _
  have h3 : Real.sqrt N ≤ 3.1623 * I := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, h1.trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have h4 : (0 : ℝ) ≤ I := hI0
  norm_num at h2 h3 ⊢
  linarith

end LJ.Local
