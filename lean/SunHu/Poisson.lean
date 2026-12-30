import SunHu.Window

/-! Splitting unordered integration in §8.1. The one-particle measure
can include any finite set of marks and a domain restriction. The
factorial argument follows the grouping in LJLow.Cint. -/
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace SunHu.Unordered

variable {E : Type*} [DecidableEq E] [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]

def tuples (I : Type) [Fintype I] := Measure.pi fun _ : I => μ
def atoms {I : Type} [Fintype I] (x : I → E) := univ.image x

theorem simple [MeasurableEq E] [NullSingletonClass μ] (I : Type) [Fintype I] :
    ∀ᵐ x ∂tuples μ I, Function.Injective x := by
  suffices ∀ᵐ x ∂tuples μ I, ∀ i j : I, x i = x j → i = j from
    this.mono (fun _ h _ _ => h _ _)
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases e : i = j
  · exact ae_of_all _ fun _ _ => e
  let A := {k : I // i = k}
  let B := {k : I // ¬i = k}
  let a : A := ⟨i,rfl⟩
  let b : B := ⟨j,e⟩
  have q : ∀ᵐ z ∂(tuples μ A).prod (tuples μ B), z.1 a ≠ z.2 b := by
    unfold tuples
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      ((measurable_pi_apply a).comp measurable_fst)
      ((measurable_pi_apply b).comp measurable_snd)).compl).mpr
    apply ae_of_all
    intro x
    apply (Measure.quasiMeasurePreserving_eval (fun _ : B => μ) b).ae
      (p:=fun y => x a ≠ y)
    rw [ae_iff]
    simp [eq_comm]
  have f := measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) (fun k => i = k)
  have z : Subtype.fintype (fun k => i = k) = Fintype.subtypeEq' i := Subsingleton.elim _ _
  rw [z] at f
  unfold tuples at *
  filter_upwards [f.quasiMeasurePreserving.ae (p:=fun z => z.1 a ≠ z.2 b) q] with x hx
  intro t
  exact (hx t).elim

variable (F : Finset E → Finset E → ℝ≥0∞)

def pair (I J : Type) [Fintype I] [Fintype J] :=
  ∫⁻ z, F (atoms z.1) (atoms z.2) ∂(tuples μ I).prod (tuples μ J)

theorem relabel {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (e : I ≃ K) (f : J ≃ L) :
    pair μ F I J = pair μ F K L := by
  let E₁ := MeasurableEquiv.piCongrLeft (fun _ : K => E) e
  let E₂ := MeasurableEquiv.piCongrLeft (fun _ : L => E) f
  have mp := (measurePreserving_piCongrLeft (fun _ : K => μ) e).prod
    (measurePreserving_piCongrLeft (fun _ : L => μ) f)
  have h {M N : Type} [Fintype M] [Fintype N] (g : M ≃ N) (x : M → E) :
      atoms (MeasurableEquiv.piCongrLeft (fun _ : N => E) g x) = atoms x := by
    have t (i : M) : MeasurableEquiv.piCongrLeft (fun _ : N => E) g x (g i) = x i :=
      Equiv.piCongrLeft_apply_apply (P:=fun _ : N => E) g x i
    ext y
    simp only [atoms,mem_image,mem_univ,true_and]
    exact ⟨fun ⟨i,a⟩ => by obtain ⟨j,rfl⟩ := g.surjective i; exact ⟨j,(t j).symm.trans a⟩,
      fun ⟨i,a⟩ => ⟨g i,(t i).trans a⟩⟩
  have t := mp.lintegral_comp_emb (E₁.prodCongr E₂).measurableEmbedding
    (fun z => F (atoms z.1) (atoms z.2))
  simpa only [pair,tuples,Prod.map_fst,Prod.map_snd,h] using t

theorem split_labels (n : ℕ) (D : Finset (Fin n)) :
    (∫⁻ x, F (D.image x) ((univ \ D).image x) ∂tuples μ (Fin n)) =
      pair μ F (Fin D.card) (Fin (n-D.card)) := by
  have e : Fintype.card {i // i ∉ D} = n-D.card := by
    rw [Fintype.card_subtype_compl]; simp
  rw [←relabel μ F (Fintype.equivFinOfCardEq (Fintype.card_coe D))
    (Fintype.equivFinOfCardEq e)]
  unfold pair tuples
  have r := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) (fun i => i ∈ D)
  have z : Subtype.fintype (fun i => i ∈ D) = (inferInstance : Fintype D) := Subsingleton.elim _ _
  rw [z] at r
  refine Eq.trans ?_ (r.lintegral_comp_emb (MeasurableEquiv.piEquivPiSubtypeProd _ _).measurableEmbedding (fun z => F (atoms z.1) (atoms z.2)))
  apply lintegral_congr
  intro x
  change _ = F (atoms (fun i : D => x i)) (atoms (fun i : {i // i ∉ D} => x i))
  congr 1 <;> ext a <;> simp [atoms,Subtype.exists]




theorem factorial {n k : ℕ} (h : k ≤ n) :
    (n.factorial : ℝ≥0∞)⁻¹ * (n.choose k : ℝ≥0∞) =
      (k.factorial : ℝ≥0∞)⁻¹ * ((n-k).factorial : ℝ≥0∞)⁻¹ := by
  have na (i : ℕ) : (i.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have u : (n.choose k : ℝ≥0∞) * (k.factorial * (n-k).factorial) = n.factorial := by
    rw [←mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  rw [← ENNReal.mul_inv (Or.inl (na k)) (Or.inr (na _))]
  apply ENNReal.eq_inv_of_mul_eq_one_left
  rw [mul_assoc,u,ENNReal.inv_mul_cancel (na _) (ENNReal.natCast_ne_top _)]

def integral (G : Finset E → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x, G (atoms x) ∂tuples μ (Fin n)

def pairIntegral : ℝ≥0∞ :=
  ∑' k : ℕ, ∑' l : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
    (l.factorial : ℝ≥0∞)⁻¹ * pair μ F (Fin k) (Fin l)

theorem regroup (f : ℕ → ℕ → ℝ≥0∞) :
    (∑' k : ℕ, ∑' l : ℕ, f k l) =
      ∑' n : ℕ, ∑ k ∈ range (n+1), f k (n-k) := by
  rw [← ENNReal.tsum_prod (f:=f),
    ← (HasAntidiagonal.sigmaAntidiagonalEquivProd (A:=ℕ)).tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  rw [←Finset.Nat.sum_antidiagonal_eq_sum_range_succ f,tsum_fintype,
    ←Finset.sum_coe_sort (antidiagonal n) fun p => f p.1 p.2]
  rfl

theorem split [MeasurableEq E] [NullSingletonClass μ]
    (h : ∀ (n : ℕ) (D : Finset (Fin n)), Measurable
      (fun x : Fin n → E => F (D.image x) ((univ \ D).image x))) :
    integral μ (fun X => ∑ D ∈ X.powerset, F D (X \ D)) = pairIntegral μ F := by
  unfold integral pairIntegral
  rw [regroup (fun k l => (k.factorial : ℝ≥0∞)⁻¹ *
    (l.factorial : ℝ≥0∞)⁻¹ * pair μ F (Fin k) (Fin l))]
  apply tsum_congr
  intro n
  have a : (∫⁻ x, ∑ D ∈ (atoms x).powerset, F D (atoms x \ D) ∂tuples μ (Fin n)) =
      ∫⁻ x, ∑ D : Finset (Fin n), F (D.image x) ((univ \ D).image x) ∂tuples μ (Fin n) := by
    apply lintegral_congr_ae
    filter_upwards [simple μ (Fin n)] with x hx
    rw [atoms,powerset_image,powerset_univ,sum_image (image_injective hx).injOn]
    simp only [image_sdiff _ _ hx]
  rw [a,lintegral_finsetSum _ (fun D _ => h n D)]
  simp_rw [split_labels μ F]
  have t := sum_powerset_apply_card (x:=(univ : Finset (Fin n)))
    (fun k => pair μ F (Fin k) (Fin (n-k)))
  rw [powerset_univ,card_univ,Fintype.card_fin] at t
  rw [t,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [nsmul_eq_mul,←mul_assoc,factorial (Nat.lt_succ_iff.mp (mem_range.mp hk))]

end SunHu.Unordered

