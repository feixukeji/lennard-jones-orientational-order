import Order.StrongFlowJets
import Orient.Thin.PlaneLimit

/-! Restrict a labelled sector to any subset, then apply a word of
coordinate derivatives and deletion differences in its given order. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.StrongFlow
open Concrete SectorPartials SectorSpace

variable {k m n : ℕ} {s : Set (Sector k)} {M : ℝ}
  {r : Run} {j : ℕ} {p : Period}

private lemma zero_track (s : Set (Sector k)) (hM : 0 ≤ M) (n : ℕ) :
    Track s M n 0 0 := by
  have base : Level s M 0 0 := fun t _ _ _ =>
    ⟨hasDerivWithinAt_const _ _ _, by simpa, by simpa⟩
  induction n with
  | zero => exact base
  | succ n ih =>
    have h (a : Axis k) : Along s a 0 0 := fun _ _ _ _ => hasDerivAt_const _ _
    exact ⟨base, fun a => ⟨0, 0, h a, h a, ih⟩⟩

private def restrict (e : Fin m → Fin k) (F : Family m) : Family k :=
  fun t x => F t (x ∘ e)

private lemma restrict_along {s' : Set (Sector m)} {F P : Family m} {i : Fin m} {d : Fin 2}
    (e : Fin m → Fin k) (inj : Function.Injective e)
    (maps : ∀ x ∈ s, x ∘ e ∈ s') (h : Along s' (i,d) F P) :
    Along s (e i,d) (restrict e F) (restrict e P) := by
  intro t ht x hx
  have eq : restrict e F t ∘ line x (e i) d = F t ∘ line (x ∘ e) i d := by
    funext u
    simp only [restrict, Function.comp_apply, line, Function.update_comp_eq_of_injective _ inj]
  change HasDerivAt (restrict e F t ∘ line x (e i) d) _ 0
  rw [eq]
  exact h t ht _ (maps x hx)

private lemma outside_along (e : Fin m → Fin k) (F : Family m) {i : Fin k}
    (hi : i ∉ range e) (d : Fin 2) : Along s (i,d) (restrict e F) 0 := by
  intro t ht x hx
  have eq : restrict e F t ∘ line x i d = fun _ => F t (x ∘ e) := by
    funext u
    refine congrArg (F t) (funext fun a => ?_)
    exact Function.update_of_ne (show e a ≠ i from fun h => hi ⟨a,h⟩) _ _
  change HasDerivAt (restrict e F t ∘ line x i d) _ 0
  rw [eq]
  exact hasDerivAt_const _ _

private lemma reindex {s' : Set (Sector m)} {F G : Family m}
    (h : Track s' M n F G) (hM : 0 ≤ M) (e : Fin m → Fin k) (inj : Function.Injective e)
    (maps : ∀ x ∈ s, x ∘ e ∈ s') :
    Track s M n (restrict e F) (restrict e G) := by
  induction n generalizing F G with
  | zero => exact fun t ht x hx => h.level t ht _ (maps x hx)
  | succ n ih =>
    refine ⟨fun t ht x hx => h.level t ht _ (maps x hx), ?_⟩
    rintro ⟨i,d⟩
    by_cases hi : i ∈ range e
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨P, Q, f, g, next⟩ := h.2 (a,d)
      exact ⟨_, _, restrict_along e inj maps f, restrict_along e inj maps g, ih next⟩
    exact ⟨0, 0, outside_along e F hi d, outside_along e G hi d, zero_track s hM n⟩

def Full (r : Run) (j : ℕ) (p : Period) (M : ℝ) (V W : ℝ → Correction) :=
  ∀ k (σ : Fin k → Bits), coloured r j σ →
    Track (domain r p k) M 7 (fun t x => sector p (V t) σ x Finset.univ)
      (fun t x => sector p (W t) σ x Finset.univ)

private lemma Full.face {V W : ℝ → Correction} (h : Full r j p M V W) (hM : 0 ≤ M)
    {σ : Fin k → Bits} (hσ : coloured r j σ) (A : Finset (Fin k)) :
    Track (domain r p k) M 7 (fun t x => sector p (V t) σ x A)
      (fun t x => sector p (W t) σ x A) := by
  let e := Thin.restrictIdx A
  have inj : Function.Injective e := Thin.restrict_inj A
  have maps (x) (hx : x ∈ domain r p k) : x ∘ e ∈ domain r p A.card :=
    fun i l ne => hx _ _ (inj.ne ne)
  have u := reindex (h _ (σ ∘ e) (fun i => hσ (e i))) hM e inj maps
  exact u.congr (domain_open r p k)
    (fun _ _ x _ => (Thin.restrict_full_sector _ _ σ x A).symm)
    (fun _ _ x _ => (Thin.restrict_full_sector _ _ σ x A).symm)

private lemma mixed_track {V W : ℝ → Correction} {σ : Fin k → Bits}
    (h : Full r j p M V W) (hM : 0 ≤ M) (hσ : coloured r j σ)
    (l : List (Op k)) (len : n + l.length = 7) (A : Finset (Fin k)) :
    Track (domain r p k) (2^l.length*M) n (fun t x => mixed l (sector p (V t) σ) x A)
      (fun t x => mixed l (sector p (W t) σ) x A) := by
  induction l generalizing n A with
  | nil =>
    simp only [List.length_nil, add_zero] at len
    subst n
    simpa only [List.length_nil, pow_zero, one_mul, mixed] using h.face hM hσ A
  | cons o l ih =>
    rw [List.length_cons] at len ⊢
    have step := ih (n := n+1) (by omega)
    rcases o with ⟨i, _|d⟩
    · have u := (step A).lower.sub (step (A.erase i)).lower
      rw [show (2:ℝ)^(l.length+1)*M = 2^l.length*M + 2^l.length*M by rw [pow_succ]; ring]
      exact u
    obtain ⟨P, Q, f, g, next⟩ := (step A).2 (i,d)
    have le : (2:ℝ)^l.length*M ≤ 2^(l.length+1)*M := by
      rw [pow_succ]
      gcongr
      exact le_mul_of_one_le_right (by positivity) (by norm_num)
    exact (next.enlarge le).congr (domain_open r p k)
      (fun t ht x hx => (f t ht x hx).deriv) (fun t ht x hx => (g t ht x hx).deriv)

private lemma smooth_faces (sol : solves r j (r.flow j)) (hp : r.a.radius j ≤ p.L)
    {σ : Fin k → Bits} (hσ : coloured r j σ) {t : ℝ} (ht : t ∈ time) :
    Thin.SmoothOn 7 (domain r p k) (sector p (r.flow j t) σ) := by
  intro A x hx
  let e := Thin.restrictIdx A
  have inj : Function.Injective e := Thin.restrict_inj A
  have smooth := (sol.2 p hp).2.1 t ht _ (x ∘ e) (σ ∘ e)
    (fun i l ne => hx _ _ (inj.ne ne)) (fun i => hσ (e i))
  have res : ContDiff ℝ 7 (fun y : Sector k => y ∘ e) :=
    contDiff_pi.mpr fun i => contDiff_apply _ _ _
  simp_rw [← Thin.restrict_full_sector p (r.flow j t) σ _ A]
  exact (smooth.comp x (f := fun y : Sector k => y ∘ e) res.contDiffAt).contDiffWithinAt

theorem Full.derivative {W : ℝ → Correction}
    (h : Full r j p M (fun t => r.flow j t - r.U j) W) (hM : 0 ≤ M)
    (sol : solves r j (r.flow j)) (hp : r.a.radius j ≤ p.L)
    {σ : Fin k → Bits} {x : Sector k} (hx : x ∈ domain r p k) (hσ : coloured r j σ)
    (l : List (Op k)) (hl : l.length ≤ 7) {t : ℝ} (ht : t ∈ time) :
    HasDerivWithinAt (fun u => mixed l (sector p (r.flow j u) σ) x Finset.univ)
      (mixed l (sector p (W t) σ) x Finset.univ) time t ∧
    |mixed l (sector p (W t) σ) x Finset.univ| ≤ 2^7*M := by
  obtain ⟨d, _, b⟩ := (mixed_track h hM hσ l (n := 7-l.length) (by omega)
    Finset.univ).level t ht x hx
  refine ⟨?_, b.trans (by gcongr; norm_num)⟩
  have init := smooth_faces sol hp hσ (left_mem_Icc.mpr zero_le_one)
  rw [sol.1] at init
  apply (d.add_const (mixed l (sector p (r.U j) σ) x Finset.univ)).congr_of_mem _ ht
  intro u hu
  have eq := Thin.mixed_sub (domain_open r p k) (smooth_faces sol hp hσ hu) init l hl hx
    Finset.univ
  exact (sub_add_cancel _ _).symm.trans (congrArg (· + _) eq.symm)

end Orient.Evo.StrongFlow
