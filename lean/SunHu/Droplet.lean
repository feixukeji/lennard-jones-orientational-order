import SunHu.Coupling
import LJLocal.GenUpper
import LJLow.ProofGibbs

/-! A direct replacement for the positive-density input of §9.2.
A fixed interior cluster has strictly favourable grand potential,
uniformly over the exterior, when μ is above the lattice energy. -/
open LJ LJ.Local LJ.LowStatement MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace SunHu.Droplet
variable {p : Powers} {lo : ℝ}

theorem cluster (gap : p.e < lo) :
    ∃ (k : ℕ) (x : Fin k → Plane), Function.Injective x ∧
      Gen.energy p.m p.n x < lo*k := by
  obtain ⟨C,_,a⟩ := Gen.exc_rows_le (Gen.pair p.n_gt p.hm)
  have t : Tendsto (fun k : ℕ => p.e+C*(Gen.surf p.n k / (k:ℝ))) atTop (𝓝 p.e) := by
    simpa using ((Gen.surf_div_tendsto p.n_gt).const_mul C).const_add p.e
  obtain ⟨k,lt,m⟩ := ((t.eventually (gt_mem_nhds gap)).and (eventually_ge_atTop 2)).exists
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  let w : Fin k ≃ Gen.rowS k :=
    (finCongr (Gen.card_rowS k)).symm.trans (Gen.rowS k).equivFin.symm
  let x := fun i => triPoint p.a (w i).val
  have inj : Function.Injective x := fun _ _ h =>
    w.injective (Subtype.ext (triPoint_injective p.a_pos.ne' h))
  have b := a _ p.a_pos k m w
  have e : 2*(Gen.pair p.n_gt p.hm).q = p.n := by unfold Gen.pair; dsimp; ring
  rw [e] at b
  have q : Gen.excess p.m p.n x ≤ C * Gen.surf p.n k := by
    rw [Gen.excess_eq p.n_gt p.hm inj]
    exact b
  refine ⟨k,x,inj,?_⟩
  change p.e+C*(Gen.surf p.n k / (k:ℝ)) < lo at lt
  rw [←mul_div_assoc,←lt_sub_iff_add_lt',div_lt_iff₀ kp] at lt
  unfold Gen.excess at q
  unfold Powers.e at lt
  linarith

theorem continuous_energy {k : ℕ} {x : Fin k → Plane} (hx : Function.Injective x)
    (p : Powers) : ContinuousAt (Gen.energy p.m p.n) x := by
  unfold ContinuousAt Gen.energy
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j hj
  have d : ContinuousAt (fun y : Fin k → Plane => dist (y i) (y j)) x :=
    ((continuous_apply i).dist (continuous_apply j)).continuousAt
  have g : dist (x i) (x j) ≠ 0 := dist_ne_zero.mpr
    (hx.ne (Finset.mem_Ioi.mp hj).ne)
  change ContinuousAt (fun y : Fin k → Plane => Gen.V p.m p.n (dist (y i) (y j))) x
  exact ((continuousAt_const.mul (d.rpow_const (.inl g))).sub
    (continuousAt_const.mul (d.rpow_const (.inl g)))).div_const _

theorem trial (gap : p.e < lo) :
    ∃ (k L : ℕ) (D : Set (Fin k → Plane)) (a : ℝ),
      0 < L ∧ MeasurableSet D ∧ 0 < volume D ∧ 0 < a ∧
      ∀ x ∈ D, (∀ i, x i ∈ innerSq 0 L 1) ∧ Gen.energy p.m p.n x ≤ lo*k-a := by
  obtain ⟨k,x,inj,u⟩ := cluster gap
  obtain ⟨R,hR⟩ := (finite_range (fun ij : Fin k × Fin 2 => |x ij.1 ij.2|)).bddAbove
  have r (i j) : |x i j| ≤ R := hR ⟨(i,j),rfl⟩
  let c : Plane := !₂[R+2,R+2]
  have e (j : Fin 2) : c j = R+2 := by fin_cases j <;> simp [c]
  let y := fun i => x i+c
  have b : Gen.energy p.m p.n y < lo*k := by
    simpa only [Gen.energy,y,dist_add_right] using u
  let a := (lo*k-Gen.energy p.m p.n y)/2
  have g : 0 < a := by unfold a; linarith
  obtain ⟨L,hL⟩ := exists_nat_gt (max 0 (2*R+4))
  have lp : 0 < (L:ℝ) := (le_max_left _ _).trans_lt hL
  let U := {v : Fin k → Plane | (∀ i j, 1 < v i j ∧ v i j < (L:ℝ)-1) ∧
    Gen.energy p.m p.n v < lo*k-a}
  have n : U ∈ 𝓝 y := by
    have s : Function.Injective y := fun _ _ e => inj (add_right_cancel e)
    have l : Gen.energy p.m p.n y < lo*k-a := by unfold a; linarith
    refine inter_mem ?_ ((continuous_energy s p).eventually (gt_mem_nhds l))
    change ∀ᶠ v in 𝓝 y, ∀ i j, 1 < v i j ∧ v i j < (L:ℝ)-1
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h : Continuous (fun v : Fin k → Plane => v i j) :=
      (EuclideanSpace.proj j).continuous.comp (continuous_apply i)
    have a := abs_le.mp (r i j)
    have d : 1 < y i j ∧ y i j < (L:ℝ)-1 := by
      simp only [y,PiLp.add_apply,e]
      constructor <;> linarith [le_max_right (0:ℝ) (2*R+4)]
    exact (h.continuousAt.eventually (lt_mem_nhds d.1)).and
      (h.continuousAt.eventually (gt_mem_nhds d.2))
  obtain ⟨D,hD,op,m⟩ := mem_nhds_iff.mp n
  refine ⟨k,L,D,a,by exact_mod_cast lp,op.measurableSet,
    volume.measure_pos_of_mem_nhds (op.mem_nhds m),g,?_⟩
  intro v hv
  obtain ⟨coords,le⟩ := hD hv
  refine ⟨fun i => mem_innerSq.mpr fun j => ?_,le.le⟩
  simpa using And.intro (coords i j).1.le (coords i j).2




def vacuum (L : ℕ) := ENNReal.ofReal (Real.exp (-(volume (Local.square 0 L)).toReal))

theorem partition (gap : p.e < lo) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ β : ℝ in atTop, ∀ μ ≥ lo, ∀ S : Config,
      vacuum L * 2 ≤ partOut p.m p.n β μ (Local.square 0 L)
        (S.out (Local.square 0 L)) := by
  obtain ⟨k,L,D,a,hL,hd,vol,ha,test⟩ := trial gap
  let w := (k.factorial : ℝ≥0∞)⁻¹ * volume D
  let v := min w 1
  have vp : 0 < v := lt_min (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by finiteness))
    vol.ne') zero_lt_one
  have vt : v ≠ ⊤ := ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)
  have d0 : (2:ℝ≥0∞)/v ≠ ⊤ := ENNReal.div_ne_top (by finiteness) vp.ne'
  have lim : Tendsto (fun β : ℝ => Real.exp (β*a)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const ha)
  refine ⟨L,hL,?_⟩
  filter_upwards [lim.eventually (eventually_ge_atTop (((2:ℝ≥0∞)/v).toReal)),
    eventually_gt_atTop 0] with β e bp μ hμ S
  have r := (ENNReal.div_le_iff vp.ne' vt).mp
    ((ENNReal.le_ofReal_iff_toReal_le d0 (Real.exp_pos (β*a)).le).mpr e)
  unfold vacuum partOut poissonInt
  apply mul_le_mul_right
  apply le_trans _ (ENNReal.le_tsum k)
  have z : (2:ℝ≥0∞) ≤ (k.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.exp (β*a))*volume D) := by
    rw [mul_left_comm]
    exact r.trans (mul_le_mul_right (min_le_left w _) _)
  apply z.trans
  apply mul_le_mul_right
  rw [←setLIntegral_const]
  have incl : D ⊆ univ.pi (fun _ : Fin k => Local.square 0 L) :=
    fun x hx i _ => innerSq_subset zero_le_one ((test x hx).1 i)
  apply le_trans _ (lintegral_mono_set incl)
  refine setLIntegral_mono' hd fun x hx => ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  obtain ⟨inside,g⟩ := test x hx
  have u := Low.GB.outerV_nonpos p.n_gt p.hm inside S
  have b := mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg (α:=ℝ) k)
  linarith [mul_le_mul_of_nonneg_left (show Gen.energy p.m p.n x +
    outerV p.m p.n x (S.out (Local.square 0 L)) - μ*k ≤ -a by linarith) bp.le]




def emptyEvent (L : ℕ) := {S : Config | S.meas (Local.square 0 L) = 0}
def vacant (n : ℕ) (_ : Fin n → Plane) : ℝ≥0∞ := if n = 0 then 1 else 0

theorem empty_meas (L : ℕ) : MeasurableSet (emptyEvent L) :=
  measurableSet_eq_fun (Config.measurable_meas_set measurable_id
    (measurable_snd (measurableSet_square 0 L))) measurable_const

theorem vacant_mass (L : ℕ) : poissonInt (Local.square 0 L) vacant = vacuum L := by
  unfold poissonInt
  rw [tsum_eq_single 0]
  · simp [vacant,vacuum,volume_pi_pi]
  · intro n hn
    simp [vacant,hn]

theorem void_prob {β μ : ℝ} {P : Measure Config} (g : GibbsState p.m p.n β μ P)
    {L : ℕ} (hl : 0 < L) (z : ∀ S : Config, vacuum L * 2 ≤
        partOut p.m p.n β μ (Local.square 0 L) (S.out (Local.square 0 L))) :
    2*P.real (emptyEvent L) ≤ 1 := by
  let f := (emptyEvent L).indicator (fun _ => (2:ℝ≥0∞))
  have k : vacuum L ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have a : ∫⁻ S, f S ∂P ≤ 1 := by
    apply Low.GB.dlr_le g (s:=(L:ℝ)) (z:=0) (by exact_mod_cast hl)
      (measurable_const.indicator (empty_meas L)) k ENNReal.ofReal_ne_top (vacant_mass L).le
    intro S n
    filter_upwards [Local.ae_injective n] with x hx inb
    have e := Config.meas_add S (measurableSet_square 0 L) hx inb
    by_cases r : n = 0
    · subst n
      rw [Set.indicator_of_mem
        (show (S.out (Local.square 0 L)).add x ∈ emptyEvent L by simpa [emptyEvent] using e) _]
      simpa [LowStatement.boltz,Gen.energy,outerV,vacant] using z S
    · have out : (S.out (Local.square 0 L)).add x ∉ emptyEvent L := by
        simp [emptyEvent,e,r]
      rw [Set.indicator_of_notMem out,mul_zero,mul_zero]
      exact zero_le
  unfold f at a
  rw [lintegral_indicator_const (empty_meas L)] at a
  simpa [measureReal_def,ENNReal.toReal_mul] using ENNReal.toReal_mono ENNReal.one_ne_top a




theorem density_lower (gap : p.e < lo) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ β : ℝ in atTop, ∀ μ ≥ lo, ∀ P : Measure Config,
      GibbsState p.m p.n β μ P → TailStationary P → c ≤ ∫ X, N X ∂P := by
  obtain ⟨L,hL,test⟩ := partition gap
  have lp : 0 < (L:ℝ) := by exact_mod_cast hL
  refine ⟨1/(2*(L:ℝ)^2),by positivity,?_⟩
  filter_upwards [test,eventually_gt_atTop 0] with β a bp μ hl P g ts
  let := g.prob
  have e := void_prob (p:=p) g hL (a μ hl)
  have b := (count_L2 (p:=p) g ⟨g.prob,ts.shift⟩ bp).integrable (by norm_num)
  obtain ⟨i,m⟩ := count_mean ts b L
  have t : ((emptyEvent L)ᶜ.indicator (fun _ => (1:ℝ))) ≤ Count L := by
    intro X
    by_cases u : X ∈ emptyEvent L
    · rw [indicator_of_notMem (notMem_compl_iff.mpr u)]
      exact Nat.cast_nonneg _
    · rw [indicator_of_mem (show X ∈ (emptyEvent L)ᶜ from u)]
      change X.meas (tile L).carrier ≠ 0 at u
      rw [Window.card,Nat.cast_ne_zero] at u
      unfold Count
      simpa using Nat.cast_le (α:=ℝ) |>.mpr (Nat.one_le_iff_ne_zero.mpr u)
  have f := integral_mono ((integrable_const _).indicator (empty_meas L).compl) i t
  rw [m,integral_indicator_const _ (empty_meas L).compl,smul_eq_mul,mul_one,
    probReal_compl_eq_one_sub (empty_meas L)] at f
  rw [div_le_iff₀ (by positivity)]
  linarith

end SunHu.Droplet

