import SunHu.DefBandCost

/-! Construction of the record inputs from perturbation estimates at
individual assignments, reference charts, retained walls and triggers. -/
open MeasureTheory Finset Real
open scoped Classical
noncomputable section
namespace SunHu.Defect

variable {b : Bounds} {β μ d : ℝ} {j : ℕ}
  {u : Layout b.g β j b.Z} {L : ℝ} {ι : Type} [Fintype ι]

structure Tests (b : Bounds) (β : ℝ) (j : ℕ) (u : Layout b.g β j b.Z) (L : ℝ) where
  allocated : Allocation u L
  success : Finset (ℕ × u.α)
  last : Finset (ℕ × u.α)
  fee : ℕ × u.α → ℝ
  success_sub : success ⊆ u.bands
  last_sub : last ⊆ u.bands
  separate : Disjoint success last
  price_success : ∀ a ∈ success, fee a ≤ b.K
  price_last : ∀ a ∈ last, fee a ≤ b.K*(1+log (b.g.R β a.1))
  other : ∀ a ∈ u.bands, a ∉ success → a ∉ last →
    Test b.K b.lam b.κ β (b.g.R β a.1) (allocated.energy a) (fee a) 0

namespace Tests
variable (q : Tests b β j u L)

def debit (a : ℕ × u.α) :=
  (if a ∈ q.success then b.κ*β else 0) +
  (if a ∈ q.last then reserve (b.g.R β a.1) else 0)

/-- The actual bit assignment must pass these tests at every positive
leaf. Distinct failed walls pay distinct terms in the bit exponent. -/
def Laws (f : BitFibre ι) (σ : ι → Bool) :=
  (∃ t : Trigger u q.success (f.exits σ), b.κ ≤ π*t.cz^2*t.rate/32) ∧
  (∀ i ∈ f.reserved, 0 ≤ f.wall i) ∧
  (∃ assign : (ℕ × u.α) → ι, (∀ a ∈ q.last, assign a ∈ f.reserved) ∧
    Set.InjOn assign q.last ∧
    ∀ a ∈ q.last, ∃ x : ℝ, 1-2/(b.g.R β a.1) ≤ x ∧ x < 1 ∧ Wall.ψ x ≤ f.wall (assign a))

theorem debit_le (h : 1 ≤ β) {f : BitFibre ι} {σ : ι → Bool}
    (data : q.Laws f σ) :
    (∑ a ∈ u.bands, q.debit a) ≤ f.charge σ := by
  obtain ⟨⟨t,k⟩,nn,assign,inside,inj,failure⟩ := data
  have z := reserve_sum f nn q.last assign inside inj (fun a => b.g.R β a.1) failure
  have e : u.bands.filter (fun a => a ∈ q.success) = q.success := by
    ext i
    rw [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨q.success_sub h,h⟩⟩
  have a : u.bands.filter (fun a => a ∈ q.last) = q.last := by
    ext i
    rw [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨q.last_sub h,h⟩⟩
  unfold debit BitFibre.charge
  rw [sum_add_distrib,←sum_filter,←sum_filter,e,a]
  exact add_le_add (t.paid h k) z

theorem paid (p : 8 ≤ β) (a : ℕ × u.α) (ha : a ∈ u.bands) :
    0 ≤ q.allocated.energy a ∧ 0 ≤ q.debit a ∧
    Test b.K b.lam b.κ β (b.g.R β a.1) (q.allocated.energy a) (q.fee a) (q.debit a) := by
  have bound : β^2 ≤ b.g.R β a.1 := Scale.lower (by linarith [b.g.growth]) _ _
  have h : 8 ≤ b.g.R β a.1 := by nlinarith
  refine ⟨q.allocated.energy_nn _,?_⟩
  by_cases s : a ∈ q.success
  · have e := disjoint_left.mp q.separate s
    rw [debit,ite_eq_left s,ite_eq_right e,add_zero]
    exact ⟨mul_nonneg b.kp.le (by linarith),.success le_rfl (q.price_success _ s)⟩
  rw [debit,ite_eq_right s,zero_add]
  by_cases k : a ∈ q.last
  · rw [ite_eq_left k]
    refine ⟨reserve_nn h,.last _ le_rfl ?_ le_rfl (q.price_last _ k)⟩
    linarith [show 0 < 2/(b.g.R β a.1) from div_pos zero_lt_two (by linarith)]
  rw [ite_eq_right k]
  exact ⟨le_rfl,q.other _ ha s k⟩

end Tests

structure BitChanges (b : Bounds) (β : ℝ) (j : ℕ) (u : Layout b.g β j b.Z)
    (d : ℝ) (f : BitFibre ι) (σ : ι → Bool) where
  U : ℕ → (ι → Bool) → ℝ
  expr : f.correction σ = U j σ - U j (fun _ => false)
  representative : ι → ℕ × u.α
  introAt : ℕ × u.α → ℕ
  P : ℝ
  pp : 0 < P
  cap : 4*P ≤ b.C
  active : ∀ i, σ i = true → representative i ∈ u.marks.selected
  installed : ∀ a ∈ u.marks.selected, Marks.side a.1 ≤ b.g.R β (introAt a)
  packing : ∀ a ∈ u.marks.selected,
    ((univ.filter (fun i => representative i = a ∧ σ i = true)).card : ℝ) ≤ P*Marks.side a.1^2
  initial : ∀ i a, a ≤ introAt (representative i) → ∀ τ, U a τ = U a (reset τ i)
  increments : ∀ i l, introAt (representative i) ≤ l → l < j → ∀ τ, ∃ v : ℝ,
    |U (l+1) τ-U l τ-v| ≤ Scale.decay d β l ∧
    |U (l+1) (reset τ i)-U l (reset τ i)-v| ≤ Scale.decay d β l

theorem BitChanges.control {f : BitFibre ι} {σ : ι → Bool}
    (temp : Temperature b.g.B d β) (h : BitChanges b β j u d f σ) :
    f.correction σ ≤ b.C*u.W := by
  rw [h.expr]
  apply (le_abs_self _).trans
  exact (remove_bits temp h.U j σ _ _ _ h.pp h.active h.installed h.packing h.initial
    h.increments).trans (mul_le_mul_of_nonneg_right h.cap u.marks.W_nonneg)

end SunHu.Defect
