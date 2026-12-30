import Orient.Vib.Mod.Line

/-! A second order chain rule for a finite Bernoulli average, with
both probabilities and values depending on the same scalar parameter. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete
open Filter Topology

private lemma average_first {ι : Type} (I : Finset ι) (p : ℝ → ι → ℝ)
    (F : ℝ → Finset ι → ℝ) (d : ι → ℝ) (G : Finset ι → ℝ) (t : ℝ)
    (hp : ∀ i ∈ I, HasDerivAt (fun x => p x i) (d i) t)
    (hf : ∀ S ⊆ I, HasDerivAt (fun x => F x S) (G S) t) :
    HasDerivAt (fun x => average I (p x) (F x))
      (average I (p t) G + ∑ i ∈ I, d i * average (I.erase i) (p t) (delta (F t) i)) t := by
  let w (S : Finset ι) (i : ι) (x : ℝ) := if i ∈ S then p x i else 1 - p x i
  let dw (S : Finset ι) (i : ι) := if i ∈ S then d i else -d i
  let q (S : Finset ι) (i : ι) := (∏ j ∈ I.erase i, w S j t) * dw S i * F t S
  have weight (S : Finset ι) (i : ι) (hi : i ∈ I) : HasDerivAt (w S i) (dw S i) t := by
    by_cases h : i ∈ S
    · simpa only [w, dw, h, ↓reduceIte] using hp i hi
    simpa only [w, dw, h, ↓reduceIte] using (hp i hi).const_sub 1
  have term (S) (hS : S ∈ I.powerset) :
      HasDerivAt (fun x => (∏ i ∈ I, w S i x) * F x S)
        ((∑ i ∈ I, q S i) + (∏ i ∈ I, w S i t) * G S) t := by
    simpa only [q, smul_eq_mul, sum_mul] using!
      (HasDerivAt.fun_finsetProd (weight S)).fun_mul (hf S (mem_powerset.mp hS))
  -- Pair each subset omitting i with the subset obtained by inserting i.
  have pair (i) (hi : i ∈ I) :
      ∑ S ∈ I.powerset, q S i = d i * average (I.erase i) (p t) (delta (F t) i) := by
    conv_lhs => arg 1; rw [← insert_erase hi]
    rw [sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib, average, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have ne : i ∉ S := notMem_mono (mem_powerset.mp hS) (notMem_erase _ _)
    have same : (∏ j ∈ I.erase i, w (insert i S) j t) = ∏ j ∈ I.erase i, w S j t := by
      refine prod_congr rfl fun j hj => ?_
      simp only [w, mem_insert, (mem_erase.mp hj).1, false_or]
    unfold q
    rw [same]
    simp only [dw, ne, mem_insert_self, ↓reduceIte, w, delta]
    ring
  have total := HasDerivAt.fun_sum (u := I.powerset) term
  rw [sum_add_distrib, sum_comm, sum_congr rfl pair, add_comm] at total
  exact total

theorem line_average {ι : Type} [DecidableEq ι] (I : Finset ι)
    (p : ℝ → ι → ℝ) (F : ℝ → Finset ι → ℝ) (d e : ι → ℝ) (G H : Finset ι → ℝ)
    (hp : ∀ i ∈ I, Line (fun t => p t i) (d i) (e i))
    (hf : ∀ S ⊆ I, Line (fun t => F t S) (G S) (H S)) :
    Line (fun t => average I (p t) (F t))
      (average I (p 0) G + ∑ i ∈ I, d i * average (I.erase i) (p 0) (delta (F 0) i))
      (average I (p 0) H +
        (∑ i ∈ I, (e i * average (I.erase i) (p 0) (delta (F 0) i) +
          2*d i * average (I.erase i) (p 0) (delta G i))) +
        ∑ i ∈ I, ∑ j ∈ I.erase i, d i*d j *
          average ((I.erase i).erase j) (p 0) (delta (delta (F 0) i) j)) := by
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› (Classical.decEq ι)
  let dp (t : ℝ) (i : ι) := deriv (fun x => p x i) t
  let DF (t : ℝ) (S : Finset ι) := deriv (fun x => F x S) t
  let D (t : ℝ) := average I (p t) (DF t) +
    ∑ i ∈ I, dp t i * average (I.erase i) (p t) (delta (F t) i)
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun x => average I (p x) (F x)) (D t) t := by
    have np : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ I, DifferentiableAt ℝ (fun x => p x i) t :=
      (eventually_all_finset I).mpr fun i hi => (hp i hi).near
    have nf : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ S ∈ I.powerset, DifferentiableAt ℝ (fun x => F x S) t :=
      (eventually_all_finset _).mpr fun S hS => (hf S (mem_powerset.mp hS)).near
    filter_upwards [np, nf] with t pt ft
    exact average_first I p F (dp t) (DF t) t (fun i hi => (pt i hi).hasDerivAt)
      (fun S hS => (ft S (mem_powerset.mpr hS)).hasDerivAt)
  have p₁ := fun i hi => (hp i hi).first
  refine ⟨near.mono fun _ h => h.differentiableAt,
    average_first I p F d G 0 p₁ (fun S hS => (hf S hS).first), ?_⟩
  have values := average_first I p DF d H 0 p₁ (fun S hS => (hf S hS).second)
  have change (i) (hi : i ∈ I) :
      average (I.erase i) (p 0) (delta (DF 0) i) = average (I.erase i) (p 0) (delta G i) := by
    refine average_congr _ fun S hS => ?_
    have sub := hS.trans (erase_subset _ _)
    exact congrArg₂ (· - ·) (hf _ (insert_subset hi sub)).first.deriv (hf _ sub).first.deriv
  rw [sum_congr rfl (fun i hi => congrArg (d i * ·) (change i hi))] at values
  have term (i) (hi : i ∈ I) :
      HasDerivAt (fun t => dp t i * average (I.erase i) (p t) (delta (F t) i))
        (e i * average (I.erase i) (p 0) (delta (F 0) i) +
          d i * (average (I.erase i) (p 0) (delta G i) +
            ∑ j ∈ I.erase i, d j * average ((I.erase i).erase j) (p 0)
              (delta (delta (F 0) i) j))) 0 := by
    have ins := average_first (I.erase i) p (fun t => delta (F t) i) d (delta G i) 0
      (fun j hj => p₁ j (mem_of_mem_erase hj)) (fun S hS => by
        have sub := hS.trans (erase_subset _ _)
        exact (hf _ (insert_subset hi sub)).first.sub (hf _ sub).first)
    have h := (hp i hi).second.mul ins
    rw [(hp i hi).first.deriv] at h
    exact h
  have eq : deriv (fun t => average I (p t) (F t)) =ᶠ[𝓝 0] D :=
    near.mono fun _ h => h.deriv
  convert (values.add (HasDerivAt.fun_sum (u := I) term)).congr_of_eventuallyEq eq using 1
  simp only [two_mul, add_mul, mul_add, mul_sum, ← mul_assoc, sum_add_distrib]
  ring

end Orient.Vib.Mod
