import ReciprocalSums.DescentCohomology.CTRoute
import ReciprocalSums.DescentCohomology.CTNames
import ReciprocalSums.DescentCohomology.CTDraw
import ReciprocalSums.DescentCohomology.CTQuay

/-!
# Integral realization of the *whole* generalized zero eigenspace
Clear actual coefficients of a basis, without projecting away Jordan
vectors. The resulting family is injective in the wall quotient.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Centre
open ReciprocalSums.Selmer Artin Bank ReciprocalSums.DescentCohomology.Dual ReciprocalSums.EllipticCurves Filter Matrix
open ReciprocalSums.DescentCohomology.Nine PowerSeries PowerSeries.WithPiTopology Module
open scoped Classical Topology PowerSeries.WithPiTopology
local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]
local notation "κ" => (algebraMap O k)
variable {J:Type} [Fintype J]

def pour (J:Type) : (J→O) →ₗ[O] (J→k) where
  toFun x j:=κ (x j)
  map_add' x y:=by funext j;exact map_add κ _ _
  map_smul' a x:=by
    funext j
    exact (map_mul κ a (x j)).trans (Algebra.smul_def a (κ (x j))).symm

omit [Fintype J] in
theorem pour_injective : Function.Injective (pour J):=by
  intro x y h
  funext j
  exact (IsFractionRing.injective O k) (congrFun h j)

theorem integral_column (x:J→k) : ∃a:ℕ,∃v:J→O,pour J v=(2:k)^a • x:=by
  choose e z h using fun j=>Bank.denominator (x j)
  let a:=Finset.univ.sup e
  refine ⟨a,fun j=>z j*(2:O)^(a-e j),?_⟩
  funext j
  have hle:e j≤a:=Finset.le_sup (f:=e) (Finset.mem_univ j)
  change κ (z j*(2:O)^(a-e j))=(2:k)^a*x j
  rw [map_mul,map_pow,map_ofNat,←h,mul_assoc,←pow_add,Nat.add_sub_of_le hle,mul_comm]

variable [DecidableEq J] (B:Matrix J J Sheet)
abbrev multiplicity := finrank k (Core B)
abbrev Key := Fin (multiplicity B)

theorem integral_core (v:J→O) : pour J v∈Core B ↔ gear B^Fintype.card J*ᵥv=0:=by
  have hv:gear B^Fintype.card J*ᵥv=0 ↔ pour J (gear B^Fintype.card J*ᵥv)=0:=by
    rw [←map_zero (pour J),pour_injective.eq_iff]
  rw [finite_horizon,hv]
  change (algebraMap O k).mapMatrix (gear B) ^ Fintype.card J *ᵥ (κ ∘ v) = _ ↔ _
  rw [←map_pow]
  have hp:pour J (gear B ^ Fintype.card J *ᵥ v)=
      (algebraMap O k).mapMatrix (gear B ^ Fintype.card J) *ᵥ (κ ∘ v):=by
    funext j
    exact RingHom.map_mulVec (algebraMap O k) (gear B ^ Fintype.card J) v j
  exact iff_of_eq (congrArg (fun y:J→k=>y=0) hp.symm)

theorem core_frame : ∃D:(Key B→O)→ₗ[O](J→O),
    Function.Injective D ∧ ∀v,gear B ^ Fintype.card J *ᵥ D v=0:=by
  let b:=Module.finBasis k (Core B)
  choose a z hz using fun j:Key B=>integral_column (b j).val
  let D:(Key B→O)→ₗ[O](J→O):=Fintype.linearCombination O z
  have hD (v:Key B→O):pour J (D v)=
      (Core B).subtype (∑j:Key B,(κ (v j)*(2:k)^a j) • b j):=by
    dsimp only [D]
    rw [Fintype.linearCombination_apply,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_smul,hz,mul_smul,IsScalarTower.algebraMap_smul,Submodule.subtype_apply]
    rfl
  refine ⟨D,?_,fun v=>(integral_core B _).mp (by rw [hD];exact Subtype.property _)⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hh:=hD v
  rw [hv,map_zero,←map_zero (Core B).subtype,(Core B).subtype_injective.eq_iff,eq_comm] at hh
  funext j
  have he:κ (v j)*(2:k)^a j=0:=
    Fintype.linearIndependent_iff.mp b.linearIndependent (fun j=>κ (v j)*(2:k)^a j) hh j
  exact (IsFractionRing.injective O k) ((mul_eq_zero.mp he).resolve_right
    (pow_ne_zero _ (by norm_num)) |>.trans (map_zero κ).symm)


variable {K:Type} [Field K] [CharZero K] {δ ε:ℚ} {p:ℕ} {V:Ultrafilter ℕ}
  {s v:ℕ→Γ K→ℕ} {I:ℕ→Set (Γ K)} {F:K→+*k} {a b n:ℕ→ℕ}
  (hm:(δ:K)≠0) (hl:(δ:K)≠1)
  {l:∀i:ℕ,J→Dual.Char (Cell (δ:K) (-1) (s i) (v i) (I i) F (a i) (b i) (n i))}
  {M:ℕ→Matrix J J Sheet} {N:ℕ}

theorem short_draw (sm:Sample p ε δ)
    (ha:Tendsto a V atTop) (hmatrix:Tendsto M V (𝓝 B))
    (hr:∀ᶠ i in V,Detailed (K:=K) l M i)
    {u:J→O} (hu:gear B^N*ᵥu=0) :
    draw hm hl l u∈short (δ:K) V N:=by
  have hz:=route_all hm hl (N:=N) ha hmatrix hr u N
  rw [hu,map_zero,route,LinearMap.comp_apply,turn_tag] at hz
  obtain ⟨c,hc⟩:=strict_cost (v:=v) (V:=V) (N:=N) sm F (step (δ:K) N (draw hm hl l u)) (fun e=>Eventually.of_forall fun i σ=>by
    funext j
    rw [step_val,draw_is_strict];rfl) hz
  have hy:=coherent_shift (b:=N) (draw_consistent hm hl l ha u)
  intro e
  filter_upwards [slab hy (Nat.le_add_right e c),hc (e+c)] with i hi hi'
  rw [Nat.add_sub_cancel_left,hi'] at hi
  intro σ j hj
  have h:=congrFun (congrFun hi.symm σ) (j-N)
  rw [step_val,Nat.sub_add_cancel hj] at h
  exact h

end ReciprocalSums.DescentCohomology.Centre
end

/-!
# Fixed finite price for the entire integral strict lattice

The lower bound is uniform in all primes in the tail and all
precisions. It is allowed to depend on an injective integral frame.
This avoids assuming it is a saturated sublattice.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Centre
open ReciprocalSums.Selmer Artin Bank ReciprocalSums.DescentCohomology.Dual ReciprocalSums.EllipticCurves Filter
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]

variable {J B:Type} [Fintype J] {D:(J→O)→ₗ[O](B→O)}
    {a e c r d:ℕ}

theorem reader_lower {u:O} (hr:r≤e) (hu:PadicInt.toZModPow e u=0) :
    PadicInt.toZModPow r u=0:=
  (no_read _ _).mpr ((pow_dvd_pow (2:O) hr).trans ((no_read _ _).mp hu))

theorem reader_cancel {u:O} (hr:r+c≤e)
    (hu:PadicInt.toZModPow e ((2:ℕ)^c • u)=0) : PadicInt.toZModPow r u=0:=by
  have h:=(reduced_iff (x:=u) (y:=0) (Nat.le_add_right r c)).mp
  rw [Nat.add_sub_cancel_left,smul_zero,map_zero,map_zero] at h
  exact h (reader_lower hr hu)

theorem frame_loss (hd:Function.Injective D) :
    ∃c:ℕ,∀x,Fresh x→∃i,PadicInt.toZModPow c (D x i)≠0:=by
  by_contra! h
  choose X hf he using h
  let V:=Ultrafilter.of (atTop:Filter ℕ)
  let v:=(V.map X).lim
  have ht:Tendsto X V (𝓝 v):=(V.map X).le_nhds_lim
  have hz:D v=0:=by
    funext i
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    obtain ⟨t,hh,h₀⟩:=((fixed_entries ht n).and
      ((eventually_ge_atTop n).filter_mono (Ultrafilter.of_le atTop))).exists
    obtain ⟨w,hw⟩:=same_read hh
    have hv:=congrArg (fun y:J→O=>D y i) hw
    simp only [map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply] at hv
    have h₁:PadicInt.toZModPow n (D (X t) i-D v i)=0:=(no_read _ _).mpr (by
      rw [hv,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact dvd_mul_right _ _)
    rw [map_sub,reader_lower h₀ (he t i),zero_sub,neg_eq_zero] at h₁
    simpa only [Pi.zero_apply,map_zero] using h₁
  have h₀:v=0:=hd (hz.trans (map_zero _).symm)
  obtain ⟨i,hi⟩:=(fixed_entries ht 1).exists
  obtain ⟨j,hj⟩:=hf i
  exact hj ((hi j).trans (by simp only [h₀,Pi.zero_apply,map_zero]))

theorem frame_separates (hD:∀x,Fresh x→∃i,PadicInt.toZModPow c (D x i)≠0)
    {x y:J→O} (hr:r+c+d≤e)
    (hh:∀j,PadicInt.toZModPow e ((2:ℕ)^d • D (x-y) j)=0) :
    ∀j,PadicInt.toZModPow r (x j)=PadicInt.toZModPow r (y j):=by
  by_contra! h
  obtain ⟨s,hs,z,hz,hx⟩:=peel_read («k»:=r) (x-y) (by
    obtain ⟨j,hj⟩:=h
    exact ⟨j,by rw [Pi.sub_apply,map_sub];exact sub_ne_zero.mpr hj⟩)
  obtain ⟨i,hi⟩:=hD z hz
  apply hi
  have he:=hh i
  rw [hx,map_nsmul D ((2:ℕ)^s) z,Pi.smul_apply,←mul_smul,←pow_add] at he
  exact reader_cancel (by omega) he

variable [Fintype B] {K:Type} [Field K] [CharZero K] {m ε:ℚ} {p n b N:ℕ}
  {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*k}
  {l:B→Dual.Char (Cell (m:K) (-1) s v I F a b n)}

theorem strict_separates (sm:Sample p ε m) (hm:(m:K)≠0) (hl:(m:K)≠1)
    (hD:∀x,Fresh x→∃i,PadicInt.toZModPow c (D x i)≠0)
    (hp:Complete (K:=K) l) (he:e≤a)
    {x y:J→O} (hr:r+c+(2*N+d+1)≤e)
    (hz:(2:ℕ)^d • portion hm hl e (pick (K:=K) l (D (x-y)))∈Walls (m:K) v N e) :
    ∀j,PadicInt.toZModPow r (x j)=PadicInt.toZModPow r (y j):=by
  have h₀:=strict_vanish sm F hz (by
    intro σ
    rw [Pi.smul_apply,portion_strict,smul_zero])
  rw [←mul_smul,show (4:ℕ)^N*2^d=2^(2*N+d) by rw [pow_add,pow_mul];rfl] at h₀
  exact frame_separates hD hr (portion_read hm hl he (picked hp _) h₀)

end ReciprocalSums.DescentCohomology.Centre
end
