import Orient.Vib.Mod.Patch

/-! Terminal `Box.Rough` and the two trace identities for a resolution
on any nonempty patch. All bands use the same coordinates on both tori. -/
noncomputable section
open LJ Real MeasureTheory Finset Orient.Concrete Orient.Vib.FinVol Orient.Vib.Cpl
open scoped RealInnerProductSpace
namespace Orient.Vib.Mod

variable {M L N k n : ℕ} {a : Params} {U : Correction} {x c C t B : ℝ}

lemma large_mass (hm : 0 < M) (ht : startMass M ≤ t) :
    1 ≤ √(2*t)*M ∧ weight M (√(2*t)) = 2*t := by
  have e : 0 < t := lt_of_lt_of_le (by unfold startMass; positivity) ht
  have p : 1 ≤ √(2*t)*M := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow,Real.sq_sqrt (by positivity)]
    unfold startMass at ht
    linarith [(div_le_iff₀ (by positivity : 0 < 2*(M:ℝ)^2)).mp ht]
  refine ⟨p,?_⟩
  rw [Cpl.weight,max_eq_right p,mul_pow,Real.sq_sqrt (by positivity),mul_div_cancel_right₀ _
    (by positivity)]

lemma rough (u : Valid a U x c C L) (v : Valid a U x c C M)
    (hm : 0 < M) (ht : startMass M ≤ t) (pt : 0 < t)
    (r : Fin N ↪ Sites L) (s : Fin N ↪ Sites M)
    {m l : ℕ} {i : Fin m → Fin N} {e : Fin l → Fin m × Fin m}
    (hr : Adjacent r i e) (hs : Adjacent s i e) (hb : 1 ≤ B) (hc : 1 ≤ B*c)
    (h₁ : (l:ℝ) ≤ B*M^2) (h₂ : (m:ℝ) ≤ B*M^2) :
    (region i e).Rough (u.chart k n pt (embed r)) (v.chart k n pt (embed s))
      B M (√(2*t)) := by
  have f := u.terminal k n pt r hr hb hc
  have g := v.terminal k n pt s hs hb hc
  refine ⟨h₁,h₂,fun j => ⟨f.1 j,g.1 j⟩,?_⟩
  simp only [Box.dir,(large_mass hm ht).1,↓reduceIte,(large_mass hm ht).2]
  exact fun j => ⟨f.2 j,g.2 j⟩

def Resolves {m : ℕ} (i : Fin m → Fin N) (b : ℕ → Band (N*2)) (l : ℕ) :=
  ∀ w : Vec (N*2), ∑ j ∈ range l, ∑ y, ⟪(b j).dir y,w⟫^2 =
    (∑ p, ∑ h : Fin 2, ⟪axis (i p) h,w⟫^2) / m

lemma Resolves.project {m l : ℕ} {i : Fin m → Fin N} {b : ℕ → Band (N*2)}
    (e : Resolves i b l) (r : Fin N ↪ Sites M) (z : Vec (dim M)) :
    ∑ j ∈ range l, ∑ y, ⟪embed r ((b j).dir y),z⟫^2 =
    (∑ p, ‖(pack M).symm z (r (i p))‖^2) / m := by
  let f := (innerSL ℝ z).comp (embed r).toContinuousLinearMap
  let w := (InnerProductSpace.toDual ℝ (Vec (N*2))).symm f
  have h (v : Vec (N*2)) : ⟪v,w⟫ = ⟪embed r v,z⟫ := by
    rw [real_inner_comm,real_inner_comm z _,InnerProductSpace.toDual_symm_apply]
    rfl
  have g := e w
  simp_rw [h,axis_value] at g
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  exact g

lemma Valid.trace_bands (u : Valid a U x c C M) (k n : ℕ) (pt : 0 < t)
    (r : Fin N ↪ Sites M) {m l : ℕ} (hm : 0 < m) {i : Fin m → Fin N}
    {b : ℕ → Band (N*2)} (e : Resolves i b l) :
    trace (regularBase a U k x n (M := M)) t =
      ∑ j ∈ range l, (b j).avg (u.chart k n pt (embed r)) := by
  let H := u.chart k n pt (embed r)
  let f := fun (p : Fin m) (z : Vec (dim M)) => ‖(pack M).symm z (r (i p))‖^2
  have hi (p) : Integrable (f p) H.P := by
    have q : MemLp id 2 H.P := gibbs_second H.smooth H.gibbs
    refine q.norm.integrable_sq.mono_nonneg (by unfold f; fun_prop)
      (.of_forall fun z => sq_nonneg _) (.of_forall fun z => ?_)
    exact (single_le_sum (f := fun a => ‖(pack M).symm z a‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ _)).trans_eq (unpack_sq z)
  have q (p) : (∫ z, f p z ∂H.P) = trace (regularBase a U k x n (M := M)) t :=
    (trace_site (u.homogeneous k n) pt (r (i p))).symm
  have h (z) : ∑ j ∈ range l, (b j).power H z = (∑ p, f p z) / m := e.project r z
  change _ = ∑ j ∈ range l, ∫ z, (b j).power H z ∂H.P
  rw [← integral_finsetSum _ (fun j _ => (b j).integrable H)]
  simp_rw [h]
  rw [integral_div,integral_finsetSum _ (fun p _ => hi p)]
  simp_rw [q]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _
    (by positivity)]

theorem chartsAt (u : Valid a U x c C L) (v : Valid a U x c C M)
    (hm : 0 < M) (ht : startMass M ≤ t) (pt : 0 < t)
    (r : Fin N ↪ Sites L) (s : Fin N ↪ Sites M)
    (hb : 1 ≤ B) (hc : 1 ≤ B*c)
    {m l : ℕ} {i : Fin m → Fin N} {e : Fin l → Fin m × Fin m}
    (hr : Adjacent r i e) (hs : Adjacent s i e)
    (h₁ : (l:ℝ) ≤ B*M^2) (h₂ : (m:ℝ) ≤ B*M^2)
    {p : ℕ} (hp : 12 ≤ p) (hM : (M:ℝ)^2 ≤ growth^p)
    (S : ℕ → Box (N*2)) (hS : S p = region i e)
    (h : ∀ j < p, Nonempty (Layer (u.chart k n pt (embed r)) (v.chart k n pt (embed s))
      B M (√(2*t)) j (S j) (S (j+1))))
    (R : Resolution (u.chart k n pt (embed r)) (v.chart k n pt (embed s))
      (S 0) B M (√(2*t)))
    {d : ℕ} (hd : 0 < d) {a₀ : Fin d → Fin N} (g : Resolves a₀ R.band R.levels) :
    ChartsAt (regularBase a U k x n (M := L)) (regularBase a U k x n (M := M)) t B := by
  refine ⟨_,_,_,u.chart k n pt (embed r),v.chart k n pt (embed s),S 0,
    ⟨zero_lt_one.trans_le hb,by exact_mod_cast hm,by positivity,p,hp,hM,S,rfl,?_,h⟩,
    R,u.trace_bands k n pt r hd g,v.trace_bands k n pt s hd g⟩
  rw [hS]
  exact rough u v hm ht pt r s hr hs hb hc h₁ h₂

end Orient.Vib.Mod
