import Order.StrongFlowJets

/-! A sector-norm remainder controls the time remainder after each
successive coordinate derivative. Representatives of the remainders
only have to agree with the actual differences on the open sector. -/
noncomputable section
open LJ Set Filter Topology
namespace Orient.Evo.StrongFlow
open Concrete SectorPartials SectorSpace

variable {k n : ℕ} {s : Set (Sector k)} {M N : ℝ} {F G : Family k}

private def Controlled (s : Set (Sector k)) (M : ℝ) (n : ℕ) (F : Family k) :=
  ∀ t ∈ time, ∀ x ∈ s, Data M x n (F t)

private def Approx (s : Set (Sector k)) (n : ℕ) (F G : Family k) :=
  ∀ t ∈ time, ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝[time] t,
    ∃ R : Sector k → ℝ, (∀ x ∈ s, Data (ε*|u-t|) x n R) ∧
      EqOn R (F u - F t - (u-t) • G t) s

private lemma value {x : Sector k} {f : Sector k → ℝ} (h : Data M x n f) : |f x| ≤ M := by
  cases n <;> exact h.1

private lemma Approx.level (h : Approx s n F G) (f : Controlled s M n F)
    (g : Controlled s N n G) : Level s (max M N) F G := by
  intro t ht x hx
  refine ⟨?_, (value (f t ht x hx)).trans (le_max_left _ _),
    (value (g t ht x hx)).trans (le_max_right _ _)⟩
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [h t ht ε hε] with u hu
  obtain ⟨R, data, eq⟩ := hu
  have b := value (data x hx)
  rw [eq hx] at b
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact b

private lemma Controlled.along (h : Controlled s M (n+1) F) (a : Axis k) :
    Along s a F (fun t => component a (F t)) :=
  fun t ht x hx => ((h t ht x hx).2.2 a).1.hasDerivAt

private lemma Approx.step (h : Approx s (n+1) F G) (hs : IsOpen s)
    (f : Controlled s M (n+1) F) (g : Controlled s N (n+1) G) (a : Axis k) :
    Approx s n (fun t => component a (F t)) (fun t => component a (G t)) := by
  intro t ht ε hε
  filter_upwards [h t ht ε hε, self_mem_nhdsWithin] with u hu ut
  obtain ⟨R, data, eq⟩ := hu
  refine ⟨component a R, fun x hx => ((data x hx).2.2 a).2, ?_⟩
  intro x hx
  have lim : Tendsto (line x a.1 a.2) (𝓝 0) (𝓝 x) := by
    simpa only [line_zero] using (line_smooth x a.1 a.2).continuous.tendsto 0
  have d := ((f.along a u ut x hx).sub (f.along a t ht x hx)).sub
    ((g.along a t ht x hx).const_mul (u-t))
  have e : HasDerivAt (R ∘ line x a.1 a.2)
      (component a (F u) x - component a (F t) x - (u-t)*component a (G t) x) 0 :=
    d.congr_of_eventuallyEq ((lim.eventually (hs.eventually_mem hx)).mono fun _ hy => eq hy)
  exact e.deriv

private lemma Approx.track (h : Approx s n F G) (hs : IsOpen s)
    (f : Controlled s M n F) (g : Controlled s N n G) : Track s (max M N) n F G := by
  induction n generalizing F G with
  | zero => exact h.level f g
  | succ n ih =>
    refine ⟨h.level f g, fun a => ⟨_, _, f.along a, g.along a, ?_⟩⟩
    exact ih (h.step hs f g a) (fun t ht x hx => ((f t ht x hx).2.2 a).2)
      (fun t ht x hx => ((g t ht x hx).2.2 a).2)

variable {r : Run} {j : ℕ} {p : Period} {w b : ℝ → Cloud → ℝ} {σ : Fin k → Bits}

private lemma read_data {u : Cloud → ℝ} (h : sectorBound r j p u M)
    (hσ : coloured r j σ) (x) (hx : x ∈ domain r p k) :
    Data M x 7 (readSector p σ u) := by
  obtain ⟨smooth, bound⟩ := h.2 k x σ hx hσ
  exact of_bound smooth bound

theorem Remainder.track (h : Remainder r j p w b)
    (f : ∀ t ∈ time, sectorBound r j p (w t) M)
    (g : ∀ t ∈ time, sectorBound r j p (b t) N) (hσ : coloured r j σ) :
    Track (domain r p k) (max M N) 7 (fun t => readSector p σ (w t))
      (fun t => readSector p σ (b t)) := by
  refine Approx.track ?_ (domain_open r p k) (fun t ht => read_data (f t ht) hσ)
    (fun t ht => read_data (g t ht) hσ)
  intro t ht ε hε
  filter_upwards [h t ht ε hε] with u hu
  exact ⟨_, read_data hu hσ, fun _ _ => rfl⟩

end Orient.Evo.StrongFlow
