import Order.JetFactors

noncomputable section
open LJ Set Real Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {z : Plane}
  {C A D : Cloud} {f : Patch} {t : ℝ}

def newCuts (r : Run) (j : ℕ) (p : Period) (z : Plane) (C A : Cloud) (f : Patch) : Fun :=
  fun u => r.refill j p (moved r j p z C f u) A * mask r j p z C A f u

def newLog (r : Run) (j : ℕ) (p : Period) (z : Plane) (C A : Cloud) (f : Patch) : Fun :=
  fun u => chemical r j p C A u + r.localH j p (moved r j p z C f u) A

def oldCuts (r : Run) (j : ℕ) (p : Period) (z : Plane) (C A D : Cloud) (f : Patch) : Fun :=
  fun u => r.a.κ * r.old j p (moved r j p z C f u) A *
    r.refill j p (moved r j p z C f u) (Run.move p u D) * mask r j p z C A f u

def oldLog (r : Run) (j : ℕ) (p : Period) (z : Plane) (C A D : Cloud) (f : Patch) (t : ℝ) : Fun :=
  fun u => log r.a.β + chemical r j p C A u +
    (r.localH j p (moved r j p z C f u) (Run.move p u D) -
      t*(r.exitRate j p (Run.move p u C ∪ A) - r.exitRate j p (Run.move p u C ∪ Run.move p u D)))

lemma new_formula (v : a.Valid) (sep : separated p a.η (C ∪ A)) (dis : Disjoint C A)
    (dom : ∀ x ∈ A, x.1 ∈ p.domain) (U : Correction) (j : ℕ) (z : Plane) (f : Patch) :
    let r := run a U
    ∀ᶠ u in 𝓝 (id : Map), newCuts r j p z C A f u * exp (newLog r j p z C A f u) =
      integrand r j p z C f A u := by
  intro r
  filter_upwards [gamma_eq v.2.2.1 sep dis dom U j z f] with u eq
  rw [integrand,newDensity,newCuts,newLog,eq,exp_add]
  ac_rfl

lemma old_formula (v : a.Valid) (cold : a.Cold) (sep : separated p a.η (C ∪ A)) (dis : Disjoint C A)
    (dom : ∀ x ∈ A, x.1 ∈ p.domain) (U : Correction) (j : ℕ) (z : Plane) (f : Patch)
    (D : Cloud) (t : ℝ) :
    let r := run a U
    ∀ᶠ u in 𝓝 (id : Map), oldCuts r j p z C A D f u * exp (oldLog r j p z C A D f t u) =
      raw r j p z t C D f A u := by
  intro r
  filter_upwards [gamma_eq v.2.2.1 sep dis dom U j z f] with u eq
  rw [raw,oldCuts,oldLog,eq,exp_add,exp_add,exp_log (show 0 < r.a.β from cold.1)]
  ac_rfl

theorem preliminary_all (w : Window) :
    ∃ d e : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L →
    weightJets a U j d p ∧ preliminaryJets a U j e p := by
  obtain ⟨d,weights⟩ := weight_jets w
  obtain ⟨e,prelim⟩ := prelim_jets w d
  refine ⟨d,e,?_⟩
  filter_upwards [weights,prelim,Vib.free_uniform w,local_scale w] with a select pre free sc
  intro n v cold U hu j hi sp p hp
  refine ⟨select n v cold U j sp p hp,pre n v cold U j sp p hp ?_⟩
  intro i ij
  have input : (run a U).Input i :=
    ⟨fun k h => hi.1 k (h.trans ij),fun k h => hi.2 k (h.trans_le ij)⟩
  have s := (free n v cold U hu i input).2
  have le : a.R i ≤ a.R j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := n.base; omega) ij)
  have lp : 0 ≤ a.Lstar := by linarith [sc.2.2.2.1,K_large a]
  exact select n v cold U i s p ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) lp).trans hp)

private def oldCutDegree (d e b : ℕ) :=
  8+(8+(8+0+(8+d+invDegree (e+1) 8))+d)+b

private def oldLogDegree (e q : ℕ) :=
  max (max 1 e+1) (max q (8+(0+e))+1)+1

lemma off_density {g : Fun} {X : Cloud} {R : ℝ} {d : ℕ}
    (off : ¬ ∃ᶠ u in 𝓝 (id : Map), g u ≠ 0) : densityEstimate X R d g :=
  vanishing_jet X R d ((not_frequently.mp off).mono fun _ h => not_not.mp h)

set_option maxHeartbeats 1200000 in
theorem interior_jets (w : Window) :
    ∃ d : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L → ∀ z ∈ p.domain, interiorJets (run a U) j d p z := by
  obtain ⟨d,e,all⟩ := preliminary_all w
  obtain ⟨b,mask'⟩ := masks w
  obtain ⟨k,rate⟩ := exit_jets w e
  obtain ⟨q,energy⟩ := localH_jets w
  obtain ⟨s,first⟩ := density_product (8+d+b) (max k q+1)
  obtain ⟨m,second⟩ := density_product (oldCutDegree d e b) (oldLogDegree k q)
  refine ⟨max s m,?_⟩
  filter_upwards [all,mask',rate,energy,large_radius w (first.and second),refill_scale w,
    local_scale w,rate_scale w] with a pair cuts exit' bound mult rs sc rc
  intro n v cold U hu j hi sp p hp z hz C A hc dom sep dis f
  let r := run a U
  let R := (a.R j:ℝ)
  have hr : 2 ≤ R := (show 2 ≤ a.β by linarith [n.big,n.cold]).trans (radius_ge n j)
  have r1 : 1 ≤ R := by linarith
  have dc : ∀ x ∈ C ∪ A, x.1 ∈ p.domain := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (hc.2 _ h).1
    exact dom _ h
  obtain ⟨weights,pre⟩ := pair n v cold U hu j hi sp p hp
  have price := exit' n v cold U j sp p hp pre z hz
  have tests := cuts n v cold U j sp p hp z C A sep dis dc f.val f.property
  have smooth := bound n v cold U hu j hi sp p hp z hz
  obtain ⟨new,old⟩ := mult n j
  constructor
  · let g := integrand r j p z C f.val A
    suffices h : densityEstimate C R s g from (h.raise r1 (le_max_left s m)).here
    by_cases active : ∃ᶠ u in 𝓝 (id : Map), g u ≠ 0
    case neg => exact off_density active
    have pos : ∃ᶠ u in 𝓝 (id : Map), 0 < weight a r.spacing j p
        (moved r j p z C f.val u) A false :=
      active.mono fun _ on => lt_of_le_of_ne (le_max_left _ _)
        (left_ne_zero_of_mul (left_ne_zero_of_mul on)).symm
    obtain ⟨near,count⟩ := fixed_sites rs n v sep dis dom f.property pos
    have b₁ := price C A A (by simpa using dc) sep sep dis dis (by simpa using near) C false
    have b₂ := smooth C A sep dis dc near C f.val false
    exact new C (newCuts r j p z C A f.val) (newLog r j p z C A f.val) g
      ((weights z C A sep dis dc f false false C).mul hr (tests count C))
      (b₁.1.add_pow hr b₂) (new_formula v sep dis dom U j z f.val)
  intro D hx dd t ht
  let g := raw r j p z t C D f.val A
  suffices h : densityEstimate (C ∪ D) R m g from (h.raise r1 (le_max_right s m)).here
  by_cases active : ∃ᶠ u in 𝓝 (id : Map), g u ≠ 0
  case neg => exact off_density active
  obtain ⟨source,fill⟩ := active_old hc hz active
  obtain ⟨na,count⟩ := fixed_sites rs n v sep dis dom f.property source
  have nd := moving_sites rs n sc hp fill
  have dy : ∀ x ∈ C ∪ D, x.1 ∈ p.domain := fun _ h => (hx.2 _ h).1
  have full : ∀ x ∈ C ∪ A ∪ D, x.1 ∈ p.domain := by
    intro x h
    rcases Finset.mem_union.mp h with a|b
    · exact dc _ a
    exact dy _ (Finset.mem_union_right _ b)
  have near : ∀ x ∈ A ∪ D, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j :=
    fun x h => (Finset.mem_union.mp h).elim (na x) (nd x)
  let X := C ∪ D
  have pay := price C A D full sep hx.1 dis dd near X true
  have loc := smooth C D hx.1 dd dy nd X f.val true
  have c₁ := old_jets hr v.2.2.1 weights pre sep dis dc z f X
  have c₂ := weights z C D hx.1 dd dy f false true X
  have kp : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have κ := fixed_cut X r1 0 (show a.κ ∈ Icc (0:ℝ) 1 from ⟨kp.le,rc.2.2⟩)
  have coeff : RelativeCut X R (oldCutDegree d e b) (oldCuts r j p z C A D f.val) :=
    ((κ.mul hr c₁).mul hr c₂).mul hr (tests count X)
  have β : Bound X 8 (fun _ => log a.β) (R^1) :=
    (fixed_bound X _ _).weaken (by
      rw [pow_one,abs_of_nonneg (log_nonneg sc.1)]
      exact (log_le_self cold.1.le).trans (radius_ge n j))
  have time : Bound X 8 (fun _ => t) (R^0) :=
    (fixed_bound X t 8).weaken (by rw [abs_of_nonneg ht.1,pow_zero]; exact ht.2)
  have bill : Bound X 8 (oldLog r j p z C A D f.val t) (R^(oldLogDegree k q)) :=
    (β.add_pow hr pay.1).add_pow hr (loc.sub_pow hr (Exit.product_power hr time pay.2))
  exact old X _ _ g coeff bill (old_formula v cold sep dis dom U j z f.val D t)

end Orient.Swap.Jet
