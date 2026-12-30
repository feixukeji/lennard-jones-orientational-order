import LJLocal.VolSetup

/-!
# Sectors of the volume lemma: the order of location and the Gaussian weights
-/

open MeasureTheory Set
open scoped Real ENNReal

namespace LJ.Local

open LJ

variable {N : ℕ}

lemma sq_comm' (u v : Plane) : sq u v = sq v u := by unfold sq; rw [norm_sub_rev]

lemma sq_sub_right (u v w : Plane) : sq (u - w) (v - w) = sq u v := by
  unfold sq; rw [sub_sub_sub_cancel_right]

lemma pos_of_some (x : Fin N → Plane) {q : Lb N} {j : Fin N} (h : q.1 = some j) :
    pos x q = x j + q.2 := by unfold pos; rw [h]; rfl

lemma pos_congr {x y : Fin N → Plane} {q : Lb N} (h : ∀ j, q.1 = some j → x j = y j) :
    pos x q = pos y q := by
  unfold pos
  rcases hq : q.1 with _ | j
  · rfl
  · change x j + q.2 = y j + q.2; rw [h j hq]

lemma measurable_pos (q : Lb N) : Measurable fun x : Fin N → Plane => pos x q := by
  unfold pos
  rcases q.1 with _ | j
  · change Measurable fun _ : Fin N → Plane => (0 : Plane) + q.2
    exact measurable_const
  · exact (measurable_pi_apply j).add_const _

lemma off_mem {Γ : AddSubgroup Plane} {F : Set Plane} {q : Lb N} (hq : q ∈ Lab Γ F) {j : Fin N}
    (h : q.1 = some j) : q.2 ∈ Γ := by
  rcases hq with ⟨_, _, h1⟩ | ⟨h1, _⟩
  · exact h1
  · rw [h] at h1; exact absurd h1 (by simp)

lemma rel_mem {Γ : AddSubgroup Plane} {F : Set Plane} (hF : ∀ v ∈ F, ∀ γ ∈ Γ, v - γ ∈ F)
    {r q : Lb N} (hr : r.2 ∈ Γ) (hq : q ∈ Lab Γ F) : rel r q ∈ Lab Γ F := by
  rcases hq with ⟨j, h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨j, h1, Γ.sub_mem h2 hr⟩
  · exact Or.inr ⟨h1, hF _ h2 _ hr⟩

section Hex

variable {Γ : AddSubgroup Plane} {F : Set Plane} {x : Fin N → Plane} {i : Fin N}
  {ν : Fin 6 → (Lab Γ F : Set (Lb N))}

lemma hex_len (h : HexAt (1 / 50) (pts Γ F x) (bL Γ F i) ν) (k : Fin 6) :
    |sq (pos x (ν k).1) (x i) - 1| ≤ 1 / 50 := by
  have h1 := h.len k
  rw [pts_bL] at h1
  exact sq_sub_one _ _ h1

lemma hex_side (h : HexAt (1 / 50) (pts Γ F x) (bL Γ F i) ν) (k : Fin 6) :
    |sq (pos x (ν (k + 1)).1) (pos x (ν k).1) - 1| ≤ 1 / 50 :=
  sq_sub_one _ _ (h.side k)

end Hex

namespace VolSetup

variable (s : VolSetup N)

/-- The configurations with cells `c`, hexagonal particles `H` and neighbours `ν`. -/
def sec (c : Fin N → ℤ × ℤ) (H : Finset (Fin N)) (ν : Fin N → Fin 6 → s.La) :
    Set (Fin N → Plane) :=
  {x | s.ok x ∧ (∀ i, x i ∈ s.Λ) ∧ (∀ i, s.cell (x i) = c i) ∧
    (∀ i, i ∈ H ↔ Hexagonal (1 / 50) (pts s.Γ s.F x) (bL s.Γ s.F i)) ∧
    ∀ i ∈ H, HexAt (1 / 50) (pts s.Γ s.F x) (bL s.Γ s.F i) (ν i)}

/-- Bonds on the whole sector. -/
def BB (c : Fin N → ℤ × ℤ) (H : Finset (Fin N)) (ν : Fin N → Fin 6 → s.La) (p : Fin N)
    (q : Lb N) : Prop :=
  q ∈ Lab s.Γ s.F ∧ ∀ x ∈ s.sec c H ν, |sq (x p) (pos x q) - 1| ≤ 1 / 50

/-- Neighbouring anchors on the whole sector. -/
def EE (c : Fin N → ℤ × ℤ) (H : Finset (Fin N)) (ν : Fin N → Fin 6 → s.La) (q q' : Lb N) :
    Prop := ∀ x ∈ s.sec c H ν, |sq (pos x q) (pos x q') - 1| ≤ 1 / 50

variable {s} {c : Fin N → ℤ × ℤ} {H : Finset (Fin N)} {ν : Fin N → Fin 6 → s.La}

lemma wheels {x0 : Fin N → Plane} (hx0 : x0 ∈ s.sec c H ν) :
    Wheels (s.BB c H ν) (s.EE c H ν) H (fun i k => (ν i k).1) where
  ne1 i hi k e := by
    have h := hex_side (hx0.2.2.2.2 i hi) k
    rw [show (ν i k).1 = (ν i (k + 1)).1 from e] at h
    unfold sq at h
    rw [sub_self, norm_zero] at h
    norm_num at h
  ne0 i hi k e := (hx0.2.2.2.2 i hi).ne k (Subtype.ext e)
  b0 i hi k := ⟨(ν i k).2, fun x hx => by
    rw [sq_comm']; exact hex_len (hx.2.2.2.2 i hi) k⟩
  b1 i hi k p hp := ⟨rel_mem s.shiftF (off_mem (ν i k).2 hp) (bs_mem_Lab _ _ i), fun x hx => by
    have h := hex_len (hx.2.2.2.2 i hi) k
    rw [pos_of_some x hp] at h
    rw [pos_rel, pos_bs, ← sq_sub_right (x p + (ν i k).1.2) (x i) (ν i k).1.2,
      add_sub_cancel_right] at *
    exact h⟩
  b2 i hi k p hp := ⟨rel_mem s.shiftF (off_mem (ν i (k + 1)).2 hp) (ν i k).2, fun x hx => by
    have h := hex_side (hx.2.2.2.2 i hi) k
    rw [pos_of_some x hp, ← sq_sub_right _ _ (ν i (k + 1)).1.2, add_sub_cancel_right] at h
    rw [pos_rel]
    exact h⟩
  e0 i hi k x hx := by rw [sq_comm']; exact hex_side (hx.2.2.2.2 i hi) k
  e1 i hi k r x hx := by
    rw [pos_rel, pos_rel, sq_sub_right, pos_bs, sq_comm']
    exact hex_len (hx.2.2.2.2 i hi) k
  sym i hi j hj k hk := by
    have ha := aLJ_pos
    have hv := off_mem (ν i k).2 hk
    have hi' := hx0.2.2.2.2 i hi
    have hm : ((some i, -(ν i k).1.2) : Lb N) ∈ Lab s.Γ s.F :=
      Or.inl ⟨i, rfl, s.Γ.neg_mem hv⟩
    obtain ⟨m, hm'⟩ := (hx0.2.2.2.2 j hj).cover ⟨_, hm⟩ (by
      intro e
      have e1 : ((some i, -(ν i k).1.2) : Lb N) = bs j := congrArg Subtype.val e
      have e2 : (some i : Option (Fin N)) = some j := (Prod.mk.inj e1).1
      have e3 : -(ν i k).1.2 = 0 := (Prod.mk.inj e1).2
      refine hi'.ne k (Subtype.ext (Prod.ext ?_ ?_))
      · exact hk.trans e2.symm
      · exact neg_eq_zero.mp e3) (by
      have h1 := hi'.norm_le le_rfl k
      rw [pts_bL] at h1 ⊢
      change ‖pos x0 (ν i k).1 - x0 i‖ ≤ _ at h1
      change ‖x0 i + -(ν i k).1.2 - x0 j‖ ≤ _
      rw [pos_of_some x0 hk, norm_sub_rev] at h1
      have e : x0 i + -(ν i k).1.2 - x0 j = x0 i - (x0 j + (ν i k).1.2) := by abel
      rw [e]
      exact h1.trans (mul_le_mul_of_nonneg_right (by norm_num) ha.le))
    exact ⟨m, by rw [hm']⟩

/-- A particle is a neighbour of at most six hexagonal ones. -/
lemma card_bdy_le {x0 : Fin N → Plane} (hx0 : x0 ∈ s.sec c H ν) :
    (bdy H fun i k => (ν i k).1).card ≤ 6 * (Finset.univ \ H).card := by
  classical
  set Fj : Fin N → Finset (Fin N) := fun j =>
    H.filter fun i => ∃ γ ∈ s.Γ, ‖x0 i - γ - x0 j‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2 with hFj
  have hsub : (bdy H fun i k => (ν i k).1) ⊆ (Finset.univ \ H).biUnion Fj := by
    intro i hi
    obtain ⟨hiH, k, j, hk, hj⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨hiH, (ν i k).1.2, off_mem (ν i k).2 hk, ?_⟩
    have h1 := (abs_le.mp ((hx0.2.2.2.2 i hiH).len k)).2
    rw [pts_bL] at h1
    change ‖pos x0 (ν i k).1 - x0 i‖ ^ 2 - aLJ ^ 2 ≤ _ at h1
    rw [pos_of_some x0 hk, norm_sub_rev] at h1
    have e : x0 i - (ν i k).1.2 - x0 j = x0 i - (x0 j + (ν i k).1.2) := by abel
    rw [e]; linarith
  have hcard : ∀ j ∈ Finset.univ \ H, (Fj j).card ≤ 6 := by
    intro j hj
    have hjH := (Finset.mem_sdiff.mp hj).2
    have hex : ∀ i, ∃ γ ∈ s.Γ, i ∈ Fj j → ‖x0 i - γ - x0 j‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2 := by
      intro i
      by_cases hi : i ∈ Fj j
      · obtain ⟨_, γ, h1, h2⟩ := Finset.mem_filter.mp hi
        exact ⟨γ, h1, fun _ => h2⟩
      · exact ⟨0, s.Γ.zero_mem, fun h => absurd h hi⟩
    choose γ hγ hγ2 using hex
    have hH : ∀ i ∈ Fj j, i ∈ H := fun i hi => (Finset.mem_filter.mp hi).1
    refine card_first (Fj j) (fun i => x0 i - γ i) (fun i hi i' hi' hne => ?_) (x0 j)
      (fun i hi => ?_) (fun i hi => hγ2 i hi)
    · rw [d0_le_iff, norm_sub_rev]
      exact hex_sep (hx0.2.2.2.2 i (hH i hi)) (hγ i) (hγ i') (fun e => hne (Prod.mk.inj e).1)
    · have h1 := hex_sep (hx0.2.2.2.2 i (hH i hi)) (hγ i) s.Γ.zero_mem (j := j)
        (fun e => hjH ((Prod.mk.inj e).1 ▸ hH i hi))
      rwa [sub_zero, norm_sub_rev] at h1
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum hcard).trans (le_of_eq ?_)
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Weights -/

variable (s c)

/-- The factor of one located particle. -/
noncomputable def gW (γ : ℝ) (e : Fin N × List (Lb N)) (x : Fin N → Plane) : ℝ≥0∞ :=
  match e.2 with
  | [] => {z | s.cell z = c e.1}.indicator 1 (x e.1)
  | [q] => bnd γ (1 / 50) (x e.1) (pos x q)
  | [q, q'] => tri γ (1 / 50) (x e.1) (pos x q) (pos x q')
  | _ :: _ :: _ :: _ => 0

/-- The sum of the squares belonging to one located particle. -/
noncomputable def gQ (e : Fin N × List (Lb N)) (x : Fin N → Plane) : ℝ :=
  (e.2.map fun q => (sq (x e.1) (pos x q) - 1) ^ 2).sum

lemma measurable_gW (γ : ℝ) (e : Fin N × List (Lb N)) : Measurable (s.gW c γ e) := by
  obtain ⟨p, A⟩ := e
  rcases A with _ | ⟨q, _ | ⟨q', _ | ⟨q'', A⟩⟩⟩
  · exact (measurable_one.indicator (s.cell_meas (c p))).comp (measurable_pi_apply p)
  · exact measurable_bnd γ _ (measurable_pi_apply p) (measurable_pos q)
  · exact measurable_tri γ _ (measurable_pi_apply p) (measurable_pos q) (measurable_pos q')
  · exact measurable_const

lemma gW_dep (γ : ℝ) (e : Fin N × List (Lb N)) (x y : Fin N → Plane) (h1 : x e.1 = y e.1)
    (h2 : ∀ q ∈ e.2, ∀ j, q.1 = some j → x j = y j) : s.gW c γ e x = s.gW c γ e y := by
  obtain ⟨p, A⟩ := e
  have h1 : x p = y p := h1
  have h3 : ∀ q ∈ A, pos x q = pos y q := fun q hq => pos_congr (h2 q hq)
  rcases A with _ | ⟨q, _ | ⟨q', _ | ⟨q'', A⟩⟩⟩
  · change Set.indicator _ _ (x p) = Set.indicator _ _ (y p); rw [h1]
  · change bnd γ _ (x p) (pos x q) = bnd γ _ (y p) (pos y q)
    rw [h1, h3 q (by simp)]
  · change tri γ _ (x p) (pos x q) (pos x q') = tri γ _ (y p) (pos y q) (pos y q')
    rw [h1, h3 q (by simp), h3 q' (by simp)]
  · rfl

/-- The bound of the integral of one factor. -/
noncomputable def cW (C0 C1 C2 : ℝ≥0∞) (e : Fin N × List (Lb N)) : ℝ≥0∞ :=
  if e.2.length = 0 then C0 else if e.2.length = 1 then C1 else C2

lemma lintegral_gW {γ : ℝ} (hγ : 0 < γ) (e : Fin N × List (Lb N)) (he : ∀ q ∈ e.2, q.1 ≠ some e.1)
    (x : Fin N → Plane) : ∫⁻ t, s.gW c γ e (Function.update x e.1 t) ≤
      cW (ENNReal.ofReal (aLJ ^ 2 / 4)) (ENNReal.ofReal (π * aLJ ^ 2 * √(π / γ)))
        (ENNReal.ofReal (2 * π * aLJ ^ 2 / (3.394 * γ))) e := by
  obtain ⟨p, A⟩ := e
  have h3 : ∀ q ∈ A, ∀ t, pos (Function.update x p t) q = pos x q := fun q hq t =>
    pos_congr fun j hj => Function.update_of_ne (fun h => he q hq (by rw [hj, h])) _ _
  have h4 : ∀ t, Function.update x p t p = t := fun t => Function.update_self _ _ _
  rcases A with _ | ⟨q, _ | ⟨q', _ | ⟨q'', A⟩⟩⟩
  · change ∫⁻ t, Set.indicator _ _ (Function.update x p t p) ≤ ENNReal.ofReal (aLJ ^ 2 / 4)
    simp only [h4]
    rw [lintegral_indicator_one (s.cell_meas _)]
    exact s.cell_vol _
  · change ∫⁻ t, bnd γ _ (Function.update x p t p) (pos (Function.update x p t) q) ≤ _
    simp only [h4, h3 q (by simp)]
    exact lintegral_bnd hγ _
  · change ∫⁻ t, tri γ _ (Function.update x p t p) (pos (Function.update x p t) q)
      (pos (Function.update x p t) q') ≤ _
    simp only [h4, h3 q (by simp), h3 q' (by simp)]
    exact lintegral_tri_exact hγ _ _
  · change ∫⁻ _, (0 : ℝ≥0∞) ≤ _
    rw [lintegral_zero]; exact zero_le

variable {c}

lemma prod_cW (C0 C1 C2 : ℝ≥0∞) (L : OL N) (hL : ∀ e ∈ L, e.2.length ≤ 2) :
    (L.map (cW C0 C1 C2)).prod = C0 ^ nk 0 L * C1 ^ nk 1 L * C2 ^ nk 2 L := by
  induction L with
  | nil => simp [nk]
  | cons e L ih =>
    have h := hL e (by simp)
    rw [List.map_cons, List.prod_cons, ih fun e' he' => hL e' (List.mem_cons_of_mem _ he'),
      nk_cons, nk_cons, nk_cons]
    unfold cW
    have h5 : e.2.length = 0 ∨ e.2.length = 1 ∨ e.2.length = 2 := by omega
    rcases h5 with h5 | h5 | h5
    · simp only [h5, if_true, if_false, zero_ne_one, OfNat.zero_ne_ofNat, add_zero, pow_succ]; ring
    · simp only [h5, if_true, if_false, one_ne_zero, OfNat.one_ne_ofNat, add_zero, pow_succ]; ring
    · simp only [h5, if_true, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, add_zero,
        pow_succ]; ring

/-- On the sector the factors are Gaussian weights. -/
lemma gW_eq {γ : ℝ} {L : OL N} (hL : Vd (s.BB c H ν) (s.EE c H ν) L) {x : Fin N → Plane}
    (hx : x ∈ s.sec c H ν) : ∀ e ∈ L, s.gW c γ e x = ENNReal.ofReal (Real.exp (-γ * gQ e x)) := by
  intro e he
  have hg := hL.good e he
  obtain ⟨p, A⟩ := e
  cases hg with
  | nil =>
    change Set.indicator _ _ (x p) = _
    rw [Set.indicator_of_mem (show x p ∈ {z | s.cell z = c p} from hx.2.2.1 p)]
    simp [gQ]
  | one h =>
    change bnd γ _ (x p) (pos x _) = _
    unfold bnd
    rw [if_pos (h.2 x hx)]
    simp [gQ]
  | two _ h1 h2 h3 =>
    change tri γ _ (x p) (pos x _) (pos x _) = _
    unfold tri
    rw [if_pos ⟨h3 x hx, h1.2 x hx, h2.2 x hx⟩]
    simp [gQ]

lemma prod_gW {γ : ℝ} {x : Fin N → Plane} (L : OL N)
    (h : ∀ e ∈ L, s.gW c γ e x = ENNReal.ofReal (Real.exp (-γ * gQ e x))) :
    (L.map fun e => s.gW c γ e x).prod =
      ENNReal.ofReal (Real.exp (-γ * (L.map fun e => gQ e x).sum)) := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.map_cons, List.prod_cons, h e (by simp),
      ih (fun e' he' => h e' (List.mem_cons_of_mem _ he')), List.map_cons, List.sum_cons,
      mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

end VolSetup

end LJ.Local
