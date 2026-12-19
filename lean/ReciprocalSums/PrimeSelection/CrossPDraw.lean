import ReciprocalSums.PrimeSelection.CrossPVoice
import ReciprocalSums.PrimeSelection.CrossPRecord
import ReciprocalSums.DescentCohomology.CTRoute

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Centre
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Scarcity
open ReciprocalSums.DescentCohomology.Centre (note note_eq prescribe pin reduced_iff)
open Artin Bank Matrix Filter
open scoped Classical Topology

local notation "O" => ℤ_[2]
section
variable {J K:Type} [Fintype J] [Field K] {m D:K}
  {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]} {a b n e c:ℕ}
  {l:J→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n)}
  {x y:Cell m D s v I F a b n} {u w:J→O}
theorem portion_match (h:e≤a)
    (hi:Function.Injective (probes (Artin.T (K:=K)) l (b+1)))
    (hx:Realizes (K:=K) l x u) (hy:Realizes (K:=K) l y w)
    (he:∀j,PadicInt.toZModPow e (u j)=PadicInt.toZModPow e (w j)) :
    portion e x=portion e y := by
  have hz:=matched hi (hx.multiple ((2:ℕ)^(a-e))) (hy.multiple ((2:ℕ)^(a-e)))
    (fun j=>(reduced_iff h).mpr (he j))
  change (2:ℕ)^(a-e) • straight x=(2:ℕ)^(a-e) • straight y
  rw [←map_nsmul,←map_nsmul,hz]

omit [Fintype J] in
theorem portion_read (h:e≤a) (hx:Realizes (K:=K) l x u)
    (hz:(2:ℕ)^c • portion e x=0) (j:J) :
    PadicInt.toZModPow e ((2:ℕ)^(c+1) • u j)=0 := by
  have ht:Artin.T (K:=K) ((2:ℕ)^c • ((2:ℕ)^(a-e) • x))=0 := by
    rw [map_nsmul,map_nsmul,hx.1,smul_zero,smul_zero]
  have h₀:=reflect_strict ht (by rw [map_nsmul,map_nsmul];exact hz)
  have h₁:=congrArg (l j) h₀
  rw [map_nsmul,map_nsmul,map_nsmul,hx.2,map_zero,←map_nsmul,←map_nsmul,←map_nsmul,
      ←mul_smul,←pow_succ',smul_comm] at h₁
  have h₂:= (note_eq (a:=a) _ (0:O)).mp (h₁.trans (map_zero _).symm)
  rw [map_zero] at h₂
  simpa only [smul_zero,map_zero] using
    ((reduced_iff (x:=(2:ℕ)^(c+1) • u j) (y:=0) h).mp (by simpa using h₂))

def Complete (l:J→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n)) : Prop :=
  Function.Injective (probes (Artin.T (K:=K)) l (b+1)) ∧
  Nat.card (Cell m D s v I F a b n)=(2^a)^(Fintype.card J*(b+1))

def pick (l:J→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n)) (u:J→O) :
    Cell m D s v I F a b n :=
  if hp:Complete (K:=K) l then (realize_vector hp.1 hp.2 u).choose else 0

theorem picked (hp:Complete (K:=K) l) (u:J→O) :
    Realizes (K:=K) l (pick (K:=K) l u) u := by
  rw [pick,dite_eq_left hp]
  exact (realize_vector hp.1 hp.2 u).choose_spec

theorem pick_add (l:J→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n)) (u w:J→O) :
    pick (K:=K) l (u+w)=pick (K:=K) l u+pick (K:=K) l w := by
  by_cases hp:Complete (K:=K) l
  · exact matched hp.1 (picked hp _) ((picked hp u).sum (picked hp w)) (fun _=>rfl)
  simp [pick,hp]

theorem pick_scale {d:ℕ} (hd:a≤d) (l:J→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n)) (r:O) (u:J→O) :
    pick (K:=K) l (r • u)=(PadicInt.toZModPow d r).val • pick (K:=K) l u := by
  by_cases hp:Complete (K:=K) l
  · refine matched hp.1 (picked hp _) ((picked hp u).multiple _) (fun j=>?_)
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,nsmul_eq_mul,map_mul,map_mul,
      map_natCast,←ZMod.cast_eq_val,PadicInt.cast_toZModPow (p:=2) a d hd r]
  simp [pick,hp]


end
local notation "k" => ℚ_[2]

variable {J K:Type} [Fintype J] [Field K] {m D:K}
  {s v:ℕ→Γ K→ℕ} {I:ℕ→Set (Γ K)} {F:K→+*k} {a b n:ℕ→ℕ}
  {V:Filter ℕ}
  {l:∀i:ℕ,J→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D (s i) (v i) (I i) F (a i) (b i) (n i))}
  {B:Matrix J J Sheet} {M:ℕ→Matrix J J Sheet} {N:ℕ}


variable [DecidableEq J]
def Detailed (l:∀i:ℕ,J→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D (s i) (v i) (I i) F (a i) (b i) (n i)))
    (M:ℕ→Matrix J J Sheet) (i:ℕ) : Prop :=
  Complete (K:=K) (l i) ∧
  ∃(A:Matrix J J (ZMod 2)) (g p:J→J×Fin (b i+1)→ℕ),
     Resolves (K:=K) A g p (l i) ∧ M i=sheet A g p


end ReciprocalSums.CrossPrime.Triad.Centre
end
