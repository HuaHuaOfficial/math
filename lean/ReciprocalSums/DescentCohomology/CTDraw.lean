import ReciprocalSums.DescentCohomology.CTVoice
import ReciprocalSums.DescentCohomology.CTRecord

/-! # The faithful finite-precision readout
The injective family of actual T-probes and its exact cardinality give
a canonical representative.  Precision is reduced only by multiplication
on the same cell. We retain the extra factor of 2 of the J-to-E map.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Centre
open ReciprocalSums.Selmer Artin Bank ReciprocalSums.DescentCohomology.Dual ReciprocalSums.EllipticCurves
open scoped Classical
local notation "O" => ℤ_[2]
variable {J K:Type} [Fintype J] [Field K] [CharZero K] {m:K}
  {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]} {a b n e c:ℕ}
  {l:J→Dual.Char (Cell m (-1) s v I F a b n)}
  {x y:Cell m (-1) s v I F a b n} {u w:J→O} (hm:m≠0) (hl:m≠1)

theorem same_iff (e:ℕ) (x y:O) :
    PadicInt.toZModPow e x=PadicInt.toZModPow e y ↔ (2:O)^e ∣ (x-y) := by
  rw [←sub_eq_zero,←map_sub,←RingHom.mem_ker,PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton,Nat.cast_ofNat]

theorem reduced_iff {x y:O} (h:e≤a) :
    PadicInt.toZModPow a ((2:ℕ)^(a-e) • x)=PadicInt.toZModPow a ((2:ℕ)^(a-e) • y) ↔
    PadicInt.toZModPow e x=PadicInt.toZModPow e y := by
  rw [same_iff,same_iff,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_sub]
  conv_lhs => lhs; rw [show a=a-e+e by omega,pow_add]
  exact mul_dvd_mul_iff_left (pow_ne_zero (a-e) (by norm_num : (2:O)≠0))

theorem portion_match (h:e≤a)
    (hi:Function.Injective (probes (Artin.T (K:=K)) l (b+1)))
    (hx:Realizes (K:=K) l x u) (hy:Realizes (K:=K) l y w)
    (he:∀j,PadicInt.toZModPow e (u j)=PadicInt.toZModPow e (w j)) :
    portion hm hl e x=portion hm hl e y := by
  have hz:=matched hi (hx.multiple ((2:ℕ)^(a-e))) (hy.multiple ((2:ℕ)^(a-e)))
    (fun j=>(reduced_iff h).mpr (he j))
  change (2:ℕ)^(a-e) • straight hm hl x=(2:ℕ)^(a-e) • straight hm hl y
  rw [←map_nsmul,←map_nsmul,hz]

omit [Fintype J] in
theorem portion_read (h:e≤a) (hx:Realizes (K:=K) l x u)
    (hz:(2:ℕ)^c • portion hm hl e x=0) (j:J) :
    PadicInt.toZModPow e ((2:ℕ)^(c+1) • u j)=0 := by
  have ht:Artin.T (K:=K) ((2:ℕ)^c • ((2:ℕ)^(a-e) • x))=0 := by
    rw [map_nsmul,map_nsmul,hx.1,smul_zero,smul_zero]
  have h₀:=reflect_strict hm hl ht (by rw [map_nsmul,map_nsmul];exact hz)
  have h₁:=congrArg (l j) h₀
  rw [map_nsmul,map_nsmul,map_nsmul,hx.2,map_zero,←map_nsmul,←map_nsmul,←map_nsmul,
      ←mul_smul,←pow_succ',smul_comm] at h₁
  have h₂:= (note_eq (a:=a) _ (0:O)).mp (h₁.trans (map_zero _).symm)
  rw [map_zero] at h₂
  simpa only [smul_zero,map_zero] using
    ((reduced_iff (x:=(2:ℕ)^(c+1) • u j) (y:=0) h).mp (by simpa using h₂))

def Complete (l:J→Dual.Char (Cell m (-1) s v I F a b n)) : Prop :=
  Function.Injective (probes (Artin.T (K:=K)) l (b+1)) ∧
  Nat.card (Cell m (-1) s v I F a b n)=(2^a)^(Fintype.card J*(b+1))

def pick (l:J→Dual.Char (Cell m (-1) s v I F a b n)) (u:J→O) :
    Cell m (-1) s v I F a b n :=
  if hp:Complete (K:=K) l then (realize_vector hp.1 hp.2 u).choose else 0

theorem picked (hp:Complete (K:=K) l) (u:J→O) :
    Realizes (K:=K) l (pick (K:=K) l u) u := by
  rw [pick,dite_eq_left hp]
  exact (realize_vector hp.1 hp.2 u).choose_spec

theorem pick_add (l:J→Dual.Char (Cell m (-1) s v I F a b n)) (u w:J→O) :
    pick (K:=K) l (u+w)=pick (K:=K) l u+pick (K:=K) l w := by
  by_cases hp:Complete (K:=K) l
  · exact matched hp.1 (picked hp _) ((picked hp u).sum (picked hp w)) (fun _=>rfl)
  simp [pick,hp]

theorem pick_scale {d:ℕ} (hd:a≤d) (l:J→Dual.Char (Cell m (-1) s v I F a b n)) (r:O) (u:J→O) :
    pick (K:=K) l (r • u)=(PadicInt.toZModPow d r).val • pick (K:=K) l u := by
  by_cases hp:Complete (K:=K) l
  · refine matched hp.1 (picked hp _) ((picked hp u).multiple _) (fun j=>?_)
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,nsmul_eq_mul,map_mul,map_mul,
      map_natCast,←ZMod.cast_eq_val,PadicInt.cast_toZModPow (p:=2) a d hd r]
  simp [pick,hp]

end ReciprocalSums.DescentCohomology.Centre
end
/-! # A linear integral map before passing to classes -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Centre
open ReciprocalSums.Selmer Artin Bank ReciprocalSums.DescentCohomology.Dual ReciprocalSums.EllipticCurves Filter
open scoped Classical
local notation "O" => ℤ_[2]
variable {J K:Type} [Fintype J] [Field K] [CharZero K] {m:K}
  {s v:ℕ→Γ K→ℕ} {I:ℕ→Set (Γ K)} {F:K→+*ℚ_[2]} {a b n:ℕ→ℕ}
  (hm:m≠0) (hl:m≠1)
  (l:∀i:ℕ,J→Dual.Char (Cell m (-1) (s i) (v i) (I i) F (a i) (b i) (n i)))

def choose_row (u:J→O) : Raw m :=
  fun e=>⟨fun i=>portion hm hl e (pick (K:=K) (l i) u),by
    change (2:ℕ)^e • (fun i=>portion hm hl e (pick (K:=K) (l i) u))=0
    exact funext fun i=>portion_bound hm hl e _⟩

def draw : (J→O) →ₗ[O] Raw m where
  toFun:=choose_row hm hl l
  map_add' u w:=by
    funext e
    apply Subtype.ext
    funext i
    change portion hm hl e (pick (K:=K) (l i) (u+w))=portion hm hl e
      (pick (K:=K) (l i) u)+portion hm hl e (pick (K:=K) (l i) w)
    rw [pick_add,map_add]
  map_smul' r u:=by
    funext e
    apply Subtype.ext
    funext i
    change portion hm hl e (pick (K:=K) (l i) (r • u))=(r • choose_row hm hl l u e).val i
    rw [act_cap_of_le (b:=max (a i) e) _ _ (le_max_right _ _),
      pick_scale (le_max_left (a i) e),map_nsmul]
    rfl

theorem draw_at (u:J→O) (e i:ℕ) :
    (draw hm hl l u e).val i=portion hm hl e (pick (K:=K) (l i) u) := rfl

theorem draw_consistent {V:Filter ℕ} (ha:Tendsto a V atTop) (u:J→O) :
    draw hm hl l u∈coherent m V := by
  intro e
  filter_upwards [ha.eventually (eventually_ge_atTop (e+1))] with i hi
  exact portion_down hm hl _ hi

theorem draw_is_strict (u:J→O) (e i:ℕ) (σ:Γ ℚ_[2]) :
    (draw hm hl l u e).val i (resGal F σ)=0 :=
  portion_strict hm hl e _ σ

theorem draw_is_off (u:J→O) (e i:ℕ) (σ:Γ K) (h:σ∈I i) :
    (draw hm hl l u e).val i σ=0 :=
  portion_off hm hl e _ σ h

end ReciprocalSums.DescentCohomology.Centre
end
