import ReciprocalSums.DescentCohomology.CTDraw
import ReciprocalSums.DescentCohomology.CTWheel
import ReciprocalSums.DescentCohomology.CTAxis

/-!
# A genuinely embedded integral lattice in the rational cochain space

The scalar loss for passage from strict representatives to the
cohomological quotient is uniform, unlike the precision.  The extra
factor of 2 in the dual isogeny is paid *after* that bound.  The
matrix in the U-action is the same coefficientwise limit.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Centre
open ReciprocalSums.Selmer Artin Bank ReciprocalSums.DescentCohomology.Dual ReciprocalSums.EllipticCurves Filter Matrix
open ReciprocalSums.DescentCohomology.Nine PowerSeries PowerSeries.WithPiTopology
open scoped Classical Topology PowerSeries.WithPiTopology
local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]

variable {J K:Type} [Fintype J] [Field K] [CharZero K] {m:K}
  {s v:ℕ→Γ K→ℕ} {I:ℕ→Set (Γ K)} {F:K→+*k} {a b n:ℕ→ℕ}
  {V:Filter ℕ} (hm:m≠0) (hl:m≠1)
  {l:∀i:ℕ,J→Dual.Char (Cell m (-1) (s i) (v i) (I i) F (a i) (b i) (n i))}
  {B:Matrix J J Sheet} {M:ℕ→Matrix J J Sheet} {N:ℕ}

def route (V:Filter ℕ) (N:ℕ)
    (l:∀i:ℕ,J→Dual.Char (Cell m (-1) (s i) (v i) (I i) F (a i) (b i) (n i))) :
    (J→O) →ₗ[O] Arena m V v N :=
  (tag m V v N).comp (draw hm hl l)

variable {p:ℕ} {ε d:ℚ}
theorem route_injective [V.NeBot]
    (sm:Sample p ε d) (hd:(d:K)≠0) (hl':(d:K)≠1)
    {l:∀i:ℕ,J→Dual.Char (Cell (d:K) (-1) (s i) (v i) (I i) F (a i) (b i) (n i))}
    (ha:Tendsto a V atTop) (hp:∀ᶠ i in V,Complete (K:=K) (l i)) (N:ℕ) :
    Function.Injective (route (K:=K) hd hl' V N l) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨c,hc⟩:=strict_cost (V:=V) (v:=v) (N:=N) sm F (draw hd hl' l u)
    (fun _=>Eventually.of_forall (draw_is_strict hd hl' l u _)) hu
  funext j
  have h₀:(2:ℕ)^(c+1) • u j=0:=by
    apply PadicInt.ext_of_toZModPow.mp
    intro e
    obtain ⟨i,⟨hi,hp'⟩,hz⟩:=(((ha.eventually (eventually_ge_atTop e)).and hp).and (hc e)).exists
    rw [map_zero]
    exact portion_read hd hl' hi (picked hp' u) hz j
  rw [nsmul_eq_mul] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide)))

variable [DecidableEq J]
def Detailed (l:∀i:ℕ,J→Dual.Char (Cell m (-1) (s i) (v i) (I i) F (a i) (b i) (n i)))
    (M:ℕ→Matrix J J Sheet) (i:ℕ) : Prop :=
  Complete (K:=K) (l i) ∧
  ∃(A:Matrix J J (ZMod 2)) (g p:J→J×Fin (b i+1)→ℕ),
     Resolves (K:=K) A g p (l i) ∧ M i=sheet A g p

omit [DecidableEq J] in
theorem gear_fixed (h:Tendsto M V (𝓝 B)) (e:ℕ) (u:J→O) :
    ∀ᶠ i in V,∀j:J,PadicInt.toZModPow e ((gear (M i)*ᵥu) j)=
        PadicInt.toZModPow e ((gear B*ᵥu) j) := by
  refine eventually_all.mpr fun j=>?_
  have hc:Continuous (fun B:Matrix J J Sheet=>(gear B*ᵥu) j):=by
    exact continuous_finsetSum _ fun l _=>(gear_continuous j l).mul continuous_const
  have ht: Tendsto (fun i=>(gear (M i)*ᵥu) j) V (𝓝 ((gear B*ᵥu) j)) :=
    (hc.tendsto B).comp h
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _
    (by positivity : 0<((2:ℕ):ℝ)^(-(e:ℤ))))] with i hi
  change dist ((gear (M i)*ᵥu) j) ((gear B*ᵥu) j) < _ at hi
  have he:=hi.le
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,
     RingHom.mem_ker,map_sub,sub_eq_zero] at he
  exact he

theorem route_law (ha:Tendsto a V atTop) (hmatrix:Tendsto M V (𝓝 B))
    (hr:∀ᶠ i in V,Detailed (K:=K) l M i) (u:J→O) :
    turn m V v N 1 (route hm hl V N l u)=route hm hl V N l (gear B*ᵥu) := by
  unfold route
  rw [LinearMap.comp_apply,LinearMap.comp_apply,turn_tag]
  apply tag_congr
  intro e
  filter_upwards [ha.eventually (eventually_ge_atTop e),hr,gear_fixed hmatrix e u] with i hi hc hf
  obtain ⟨hp,A,g,p,hg,hp'⟩:=hc
  have hx:Realizes (K:=K) (l i) (Artin.U (K:=K) (pick (K:=K) (l i) u)) (gear (M i)*ᵥu):=by
    rw [hp',gear_sheet]
    exact (picked hp u).advance hg
  have eq:=portion_match hm hl hi hp.1 hx (picked hp (gear B*ᵥu)) hf
  have h':=portion_step hm hl (pick (K:=K) (l i) u) 1 e
  rw [pow_one] at h'
  exact h'.symm.trans eq

theorem route_all (ha:Tendsto a V atTop) (hmatrix:Tendsto M V (𝓝 B))
    (hr:∀ᶠ i in V,Detailed (K:=K) l M i) (u:J→O) (b':ℕ) :
    turn m V v N b' (route hm hl V N l u)=route hm hl V N l (gear B^b'*ᵥu) := by
  induction b' with
  | zero => rw [pow_zero,one_mulVec,turn_zero]
  | succ b' ih =>
    rw [pow_succ',Nat.add_comm b' 1,←turn_law,ih,route_law hm hl ha hmatrix hr,
      mulVec_mulVec]

end ReciprocalSums.DescentCohomology.Centre
end
