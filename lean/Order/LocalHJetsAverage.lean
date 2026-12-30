import Orient.Swap.Raw.Point
import Orient.Evo.Low.Average

/-! In one direction at most one Bernoulli parameter changes. All other
probabilities stay in an average of total mass one. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet.LocalBound
open Concrete

variable {ι : Type} {I : Finset ι} {X : Cloud} {k : ℕ} {K M D : ℝ}
  {p : ι → Fun} {F : Finset ι → Fun}

def mix (I : Finset ι) (p : ι → Fun) (F : Finset ι → Fun) (u : Map) :=
  average I (fun i => p i u) (fun S => F S u)

private lemma frozen (o : Dir) (u : Map)
    (fixed : ∀ i ∈ I, ∀ t, p i (line u o t) = p i u)
    (df : ∀ S ⊆ I, DifferentiableAt ℝ (fun t => F S (line u o t)) 0) :
    HasDerivAt (fun t => mix I p F (line u o t))
      (mix I p (fun S => diff o (F S)) u) 0 := by
  have eq (t) : mix I p F (line u o t) =
      average I (fun i => p i u) (fun S => F S (line u o t)) :=
    Evo.Low.avg_match I (fun i hi => fixed i hi t) _
  simp only [eq]
  unfold mix average
  exact HasDerivAt.fun_sum fun S hS =>
    (df S (Finset.mem_powerset.mp hS)).hasDerivAt.const_mul _

private lemma live {i : ι} (hi : i ∈ I) (o : Dir) (u : Map)
    (fixed : ∀ j ∈ I.erase i, ∀ t, p j (line u o t) = p j u)
    (dp : DifferentiableAt ℝ (fun t => p i (line u o t)) 0)
    (df : ∀ S ⊆ I, DifferentiableAt ℝ (fun t => F S (line u o t)) 0) :
    HasDerivAt (fun t => mix I p F (line u o t))
      (mix I p (fun S => diff o (F S)) u + diff o (p i) u *
        (mix (I.erase i) p (fun S => F (insert i S)) u + -mix (I.erase i) p F u)) 0 := by
  let J := I.erase i
  have eq (G : Finset ι → Fun) (v) :
      mix I p G v = (1-p i v)*mix J p G v + p i v*mix J p (fun S => G (insert i S)) v := by
    conv_lhs => rw [← Finset.insert_erase hi]
    exact Evo.Low.avg_insert (fun A => G A v) (fun j => p j v) (Finset.notMem_erase i I)
  have a := frozen (F := F) o u fixed (fun S h => df S (h.trans (Finset.erase_subset ..)))
  have b := frozen (F := fun S => F (insert i S)) o u fixed
    (fun S h => df _ (Finset.insert_subset hi (h.trans (Finset.erase_subset ..))))
  have h := ((dp.hasDerivAt.const_sub 1).mul a).add (dp.hasDerivAt.mul b)
  simp only [at_zero] at h
  simp only [eq]
  convert h using 1
  unfold diff J
  ring

lemma mix_bound (len : k ≤ 8) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (hd : 1 + 2^7*(M*2) ≤ D)
    {site : ι → Plane} (inj : InjOn site (I : Set ι))
    (range : ∀ i, p i id ∈ Icc (0:ℝ) 1)
    (locality : ∀ i ∈ I, ∀ o : Dir, site i ≠ o.1 → ∀ u t, p i (line u o t) = p i u)
    (hp : ∀ i ∈ I, Bound X k (p i) M) (hf : ∀ S ⊆ I, Bound X k (F S) K) :
    Bound X k (mix I p F) (D^k*K) := by
  have d : 1 ≤ D := by linarith
  have dn := zero_le_one.trans d
  induction k generalizing I F with
  | zero =>
    rw [Bound,pow_zero,one_mul]
    exact average_bound range fun S sub => (hf S sub).value
  | succ k ih =>
    have len' : k ≤ 8 := by omega
    have result (o) (ho : Allowed X o) : ∃ G : Fun, Bound X k G (D^(k+1)*K) ∧
        ∀ᶠ u in 𝓝 (id : Map), HasDerivAt (fun t => mix I p F (line u o t)) (G u) 0 := by
      have df : ∀ᶠ u in 𝓝 (id : Map), ∀ S ⊆ I,
          DifferentiableAt ℝ (fun t => F S (line u o t)) 0 := by
        have ev := I.powerset.eventually_all.mpr fun S hS =>
          (hf S (Finset.mem_powerset.mp hS)).2.1 o ho
        exact ev.mono fun u hu S sub => hu S (Finset.mem_powerset.mpr sub)
      have base := ih (F := fun S => diff o (F S)) len' inj locality (fun i h => (hp i h).down)
        (fun S sub => (hf S sub).2.2 o ho)
      by_cases hit : ∃ i ∈ I, site i = o.1
      · obtain ⟨i,hi,e⟩ := hit
        have sub := Finset.erase_subset i I
        have rec' (G : Finset ι → Fun) (h : ∀ S ⊆ I.erase i, Bound X k (G S) K) :=
          ih (I := I.erase i) (F := G) len' (inj.mono (fun _ hj => sub hj))
            (fun j hj => locality j (sub hj)) (fun j hj => (hp j (sub hj)).down) h
        have a := rec' F (fun S hS => (hf S (hS.trans sub)).down)
        have b := rec' (fun S => F (insert i S))
          (fun S hS => (hf _ (Finset.insert_subset hi (hS.trans sub))).down)
        refine ⟨_,(base.add (((hp i hi).2.2 o ho).mul (b.add a.neg))).weaken ?_,?_⟩
        · have prev : k ≤ 7 := Nat.le_of_succ_le_succ len
          have h : 1 + 2^k*(M*2) ≤ D := le_trans (by gcongr; norm_num) hd
          exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right h
            (by positivity : 0 ≤ D^k*K)).trans_eq (by ring))
        filter_upwards [df,(hp i hi).2.1 o ho] with u du di
        refine live hi o u (fun j hj => locality j (sub hj) o ?_ u) di du
        exact fun eq => (Finset.mem_erase.mp hj).1 (inj (sub hj) hi (eq.trans e.symm))
      refine ⟨_,base.weaken (by gcongr; omega),?_⟩
      exact df.mono fun u hu => frozen o u
        (fun i hi => locality i hi o (fun e => hit ⟨i,hi,e⟩) u) hu
    rw [Bound]
    refine ⟨(average_bound range (fun S hS => (hf S hS).value)).trans
      (le_mul_of_one_le_left hk (one_le_pow₀ d)),fun o ho => ?_,fun o ho => ?_⟩
    · obtain ⟨_,_,h⟩ := result o ho
      exact h.mono fun _ hu => hu.differentiableAt
    obtain ⟨_,b,h⟩ := result o ho
    exact b.congr (h.mono fun _ hu => hu.deriv.symm)

end Orient.Swap.Jet.LocalBound
