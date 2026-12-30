import Orient.Thin.Expansion

/-! Divided differences on a labelled sector. Only the values at the
vertices are needed to pass through an integral or an infinite sum. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ
open scoped Classical
namespace Orient.Thin.Cluster
variable {k : ℕ} {x : Args k} {A : Finset (Fin k)}

abbrev Grid (k : ℕ) := List (Op k × ℝ)
abbrev Step (k : ℕ) := Op k × ℝ

def shift (q : Step k) : Args k := match q.1.2 with
  | none => 0
  | some j => q.2 • dir q.1.1 j

def omitAt (q : Step k) (A : Finset (Fin k)) :=
  if q.1.2 = none then A.erase q.1.1 else A

def divisor (q : Step k) : ℝ := if q.1.2 = none then 1 else q.2

def endpoints (q : Step k) (f : SectorFn k) (x : Args k) (A : Finset (Fin k)) :=
  (f (x+shift q) A - f x (omitAt q A)) / divisor q

def radius (L : Grid k) := (L.map fun q => ‖shift q‖).sum

def delta : Grid k → SectorFn k → SectorFn k
  | [], f => f
  | q::L, f => delta L (endpoints q f)

variable {L : Grid k} {f g : SectorFn k} {s : Set (Args k)} {b R : ℝ}

lemma radius_nonneg (L : Grid k) : 0 ≤ radius L :=
  List.sum_nonneg (fun _ h => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact norm_nonneg _)

lemma radius_cons (q : Step k) (L : Grid k) : radius (q::L) = ‖shift q‖ + radius L := by
  simp [radius]

lemma delta_congr (h : ∀ z, ‖z-x‖ ≤ radius L → ∀ A, f z A = g z A) :
    delta L f x A = delta L g x A := by
  induction L generalizing f g with
  | nil => exact h _ (by simp [radius]) _
  | cons q L ih =>
    rw [delta,delta]
    simp only [radius_cons] at h
    refine ih fun z hz C => ?_
    have ht : ‖z+shift q-x‖ ≤ ‖shift q‖ + radius L := by
      rw [show z+shift q-x=shift q+(z-x) by abel]
      exact (norm_add_le _ _).trans (by gcongr)
    rw [endpoints,endpoints,h _ ht,h z (hz.trans (le_add_of_nonneg_left (norm_nonneg _)))]

lemma delta_sum {ι : Type*} (T : Finset ι) (F : ι → SectorFn k) (L : Grid k) :
    delta L (fun z B => ∑ i ∈ T, F i z B) x A = ∑ i ∈ T, delta L (F i) x A := by
  induction L generalizing F with
  | nil => rfl
  | cons q L ih =>
    simp only [delta]
    rw [← ih (fun i => endpoints q (F i))]
    congr 1
    funext z B
    simp only [endpoints,← Finset.sum_div,Finset.sum_sub_distrib]

lemma delta_sub (f g : SectorFn k) (L : Grid k) :
    delta L (fun z B => f z B - g z B) x A = delta L f x A - delta L g x A := by
  induction L generalizing f g with
  | nil => rfl
  | cons q L ih =>
    rw [delta,delta,delta,← ih]
    congr 1
    funext z B
    simp only [endpoints]
    ring

lemma delta_div (f : SectorFn k) (L : Grid k) (t : ℝ) :
    delta L (fun z B => f z B / t) x A = delta L f x A / t := by
  induction L generalizing f with
  | nil => rfl
  | cons q L ih =>
    rw [delta,delta,← ih]
    congr 1
    funext z B
    simp only [endpoints]
    ring

lemma delta_hasSum {F : ℕ → SectorFn k}
    (h : ∀ z, ‖z-x‖ ≤ radius L → ∀ B, HasSum (fun n => F n z B) (f z B)) :
    HasSum (fun n => delta L (F n) x A) (delta L f x A) := by
  induction L generalizing F f with
  | nil => exact h _ (by simp [radius]) _
  | cons q L ih =>
    simp only [delta]
    refine ih (F := fun n => endpoints q (F n)) ?_
    intro z hz B
    simp only [radius_cons] at h
    have ht : ‖z+shift q-x‖ ≤ ‖shift q‖ + radius L := by
      rw [show z+shift q-x=shift q+(z-x) by abel]
      exact (norm_add_le _ _).trans (by gcongr)
    exact ((h _ ht B).sub (h z (hz.trans (le_add_of_nonneg_left (norm_nonneg _)))
      (omitAt q B))).div_const _

lemma delta_integral {δ : Type*} [MeasurableSpace δ] {ν : Measure δ} [IsFiniteMeasure ν]
    {F : δ → SectorFn k}
    (h : ∀ z, ‖z-x‖ ≤ radius L → ∀ B, Nice ν (fun y => F y z B)) :
    Nice ν (fun y => delta L (F y) x A) ∧
      delta L (fun z B => ∫ y, F y z B ∂ν) x A = ∫ y, delta L (F y) x A ∂ν := by
  induction L generalizing F with
  | nil => exact ⟨h _ (by simp [radius]) _,rfl⟩
  | cons q L ih =>
    simp only [delta]
    simp only [radius_cons] at h
    have h1 (z) (hz : ‖z-x‖ ≤ radius L) (B) : Nice ν (fun y => F y (z+shift q) B) := by
      apply h
      rw [show z+shift q-x=shift q+(z-x) by abel]
      exact (norm_add_le _ _).trans (by gcongr)
    have h2 (z) (hz : ‖z-x‖ ≤ radius L) (B) : Nice ν (fun y => F y z (omitAt q B)) :=
      h z (hz.trans (le_add_of_nonneg_left (norm_nonneg _))) _
    have h3 (z) (hz : ‖z-x‖ ≤ radius L) (B) :
        Nice ν (fun y => endpoints q (F y) z B) := by
      simp only [endpoints,div_eq_mul_inv]
      exact ((h1 z hz B).sub (h2 z hz B)).mul (Nice.const _ _)
    obtain ⟨hn,he⟩ := ih (F := fun y => endpoints q (F y)) h3
    refine ⟨hn,Eq.trans (delta_congr ?_) he⟩
    intro z hz B
    simp only [endpoints,integral_div]
    rw [integral_sub (h1 z hz B).integrable (h2 z hz B).integrable]

lemma mixed_of_delta (hs : IsOpen s) (hx : x ∈ s)
    {l : List (Op k)} (hf : SmoothOn l.length s f) (hR : 0 < R)
    (h : ∀ L : Grid k, L.map Prod.fst = l → radius L < R → |delta L f x A| ≤ b) :
    |mixed l f x A| ≤ b := by
  induction l generalizing s R f with
  | nil => exact h [] rfl (by simpa [radius])
  | cons o l ih =>
    rw [List.length_cons] at hf
    rcases o with ⟨i,_|j⟩
    · let g : SectorFn k := fun z B => f z (B.erase i)
      have hg : SmoothOn (l.length+1) s g := fun B => hf _
      have hd : SmoothOn l.length s (fun z B => f z B - g z B) :=
        fun B => ((hf B).sub (hg B)).of_le (by simp)
      have e := mixed_sub hs hf hg l (Nat.le_succ _) hx A
      unfold g at e
      rw [mixed_erase] at e
      simp only [mixed]
      rw [← e]
      refine ih hs hx hd hR fun L hl hr => ?_
      have h1 := h (((i,none),1)::L) (by simp [hl]) (by simpa [radius_cons,shift])
      have he : endpoints ((i,none),1) f = fun z B => f z B - g z B := by
        funext z B; simp [endpoints,omitAt,shift,divisor,g]
      rwa [delta,he] at h1
    let v := dir i j
    have hc : Continuous fun t : ℝ => x+t • v := by fun_prop
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • v ∈ s :=
      hc.continuousAt.continuousWithinAt.eventually (hs.eventually_mem (by simpa))
    have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • v‖ < R :=
      ((continuous_id.smul continuous_const).norm.continuousAt.continuousWithinAt
        (s := Ioi (0:ℝ))).eventually (gt_mem_nhds (by simpa))
    have hd := ((hf.mixed hs l (m := 1) (by omega)) A).differentiableOn (by simp)
    have hl := line_zero (hd.differentiableAt (hs.mem_nhds hx)) v
    have he := hasDerivAt_iff_tendsto_slope_zero.mp hl
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun _ h => ne_of_gt h)
    rw [mixed_dir,hl.deriv]
    refine le_of_tendsto (he.mono_left hle).abs ?_
    filter_upwards [ht,hn] with t ht hn
    let U := s ∩ (fun z => z+t • v) ⁻¹' s
    have hu : IsOpen U := hs.inter (hs.preimage (continuous_id.add_const _))
    have hq : SmoothOn l.length U (Thin.quotient v t f) := by
      intro B
      have hh : ContDiffOn ℝ (l.length+1 : ℕ) (fun z => f (z+t • v) B) U :=
        (hf B).comp (contDiffOn_id.add contDiffOn_const) fun _ h => h.2
      exact ((hh.sub ((hf B).mono inter_subset_left)).div_const t).of_le (by simp)
    have h1 := ih hu ⟨hx,ht⟩ hq (sub_pos.mpr hn) (by
      intro L hL hr
      have h2 := h (((i,some j),t)::L) (by simp [hL]) (by
        rw [radius_cons]; change ‖t • v‖ + radius L < R; linarith)
      have he : endpoints ((i,some j),t) f = Thin.quotient v t f := by
        funext z B; simp [endpoints,omitAt,shift,divisor,Thin.quotient,v]
      rwa [delta,he] at h2)
    rw [mixed_quotient hs hf l (Nat.le_succ _) hx ht] at h1
    simpa only [zero_add,zero_smul,add_zero,smul_eq_mul,div_eq_inv_mul] using h1

end Orient.Thin.Cluster
