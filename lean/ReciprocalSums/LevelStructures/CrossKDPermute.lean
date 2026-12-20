import ReciprocalSums.WeilPairing.Low
import ReciprocalSums.LevelStructures.CrossKActual
import ReciprocalSums.Cohomology.CrossMThread

/-! Finite dyadic testing directly on the three-root curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.CrossPrime.Triad.Duo
open ReciprocalSums.Selmer (Γ Ω ι emb_zero)
open ReciprocalSums.EllipticCurves.Tower (Loc)
open Filter
open scoped Classical Topology
open ReciprocalSums.WeilPairing (Symbols UnitsAdd dyadic_even scalar scalar_inj push unit_divides)
open ReciprocalSums.WeilPairing.Descent (Split constant_scalar)
open ReciprocalSums.WeilPairing.Permutations (sum_split)
open Finset
variable {K:Type} [Field K] [CharZero K] {α β:K}
variable {I:Type} [Fintype I]
variable {k:Γ K→Equiv.Perm I} {w:I→ℕ} {P Q:I→Geom α β}
variable {N:ℕ}
variable (hα:α≠0) (hm:β≠0) (hl:α≠β)

def fiber (N:ℕ) (P Q:I→Geom α β) (r:I→UnitsAdd (Ω K)) (k:Γ K→Equiv.Perm I)
    (g:Γ K) (i:I) :=
  (native hα hm hl).aux N (P i) (Q i) (G5.CTSk.actHom (stable α β) g (P (k g i))) (G5.CTSk.actHom (stable α β) g (Q (k g i)))+
    r i-push g (r (k g i))

variable {r:I→UnitsAdd (Ω K)}

lemma fiber_loc (hL:Loc k) (P Q:I→Geom α β) (N:ℕ) (r:I→UnitsAdd (Ω K)) (i:I) :
    Loc (fun g=>fiber hα hm hl N P Q r k g i):=by
  intro g
  have hp (x:Geom α β) : ∀ᶠ f:Γ K in 𝓝 g,G5.CTSk.actHom (stable α β) f x=G5.CTSk.actHom (stable α β) g x:=by
    exact loc_move x g
  have hr:∀ᶠ f:Γ K in 𝓝 g,push f (r (k g i))=push g (r (k g i)):=
    (constant_scalar (r (k g i)).toMul g).mono fun _ h=>congrArg Additive.ofMul h
  filter_upwards [hL g,hp (P (k g i)),hp (Q (k g i)),hr] with f hk ep eq er
  simp only [fiber,hk,ep,eq,er]

lemma fiber_killed (hn:Even N) (hr:∀i,N • r i=(native hα hm hl).prim N (P i) (Q i))
    (hp:∀g i,N • G5.CTSk.actHom (stable α β) g (P (k g i))=N • P i)
    (hq:∀g i,N • G5.CTSk.actHom (stable α β) g (Q (k g i))=N • Q i)
    (g:Γ K) (i:I) : N • fiber hα hm hl N P Q r k g i=0:=by
  rw [fiber,nsmul_sub,nsmul_add,Symbols.aux_pow _ hn (hp g i) (hq g i),←map_nsmul,
    hr,hr,(natural_act hα hm hl g).prim]
  abel

lemma fiber_delta (hn:Even N)
    (hk:∀g h i,k (g*h) i=k h (k g i))
    (hp:∀g i,N • G5.CTSk.actHom (stable α β) g (P (k g i))=N • P i)
    (hq:∀g i,N • G5.CTSk.actHom (stable α β) g (Q (k g i))=N • Q i)
    (r:I→UnitsAdd (Ω K)) (g h:Γ K) (i:I) :
    (native hα hm hl).pair N (G5.CTSk.act (stable α β) g (P (k g i))-P i)
        (G5.CTSk.act (stable α β) g (G5.CTSk.act (stable α β) h (Q (k h (k g i)))-Q (k g i)))=
      fiber hα hm hl N P Q r k g i+push g (fiber hα hm hl N P Q r k h (k g i))-
        fiber hα hm hl N P Q r k (g*h) i:=by
  have hq':N • G5.CTSk.actHom (stable α β) g (G5.CTSk.actHom (stable α β) h (Q (k h (k g i))))=N • G5.CTSk.actHom (stable α β) g (Q (k g i)):=by
    rw [←map_nsmul,hq,map_nsmul]
  have ea (T:Geom α β):G5.CTSk.actHom (stable α β) (g*h) T=G5.CTSk.actHom (stable α β) g (G5.CTSk.actHom (stable α β) h T):=G5.CTSk.act_mul (h:=stable α β) g h T
  have ep (x:UnitsAdd (Ω K)):push (g*h) x=push g (push h x):=by
    apply scalar_inj
    rfl
  change (native hα hm hl).pair N (G5.CTSk.actHom (stable α β) g (P (k g i))-P i)
        (G5.CTSk.actHom (stable α β) g (G5.CTSk.actHom (stable α β) h (Q (k h (k g i)))-Q (k g i)))=_
  rw [map_sub,←(native hα hm hl).aux_delta (p'':=G5.CTSk.actHom (stable α β) g (G5.CTSk.actHom (stable α β) h (P (k h (k g i)))))
    (q:=Q i) hn (hp g i) hq']
  simp only [fiber,hk,ea,ep,map_sub,map_add,(natural_act hα hm hl g).aux]
  abel

theorem permuted_cup (k:Γ K→Equiv.Perm I) (hL:Loc k)
    (hk:∀g h i,k (g*h) i=k h (k g i))
    (e:ℕ) (w:I→ℕ) (hw:∀g i,w (k g i)≡w i [MOD (2:ℕ)^e])
    (P Q:I→Geom α β)
    (hp:∀g i,(2:ℕ)^e • (G5.CTSk.act (stable α β) g (P (k g i))-P i)=0)
    (hq:∀g i,(2:ℕ)^e • (G5.CTSk.act (stable α β) g (Q (k g i))-Q i)=0) :
    Split ⊤ (2^e) (fun g h=>∏ i,pairing hα hm hl e
        (G5.CTSk.act (stable α β) g (P (k g i))-P i) (G5.CTSk.act (stable α β) g (G5.CTSk.act (stable α β) h (Q (k h (k g i)))-Q (k g i)))^(w i)):=by
  cases e with
  | zero=>
    exact ⟨fun _=>1,fun _=>Eventually.of_forall fun _=>rfl,fun _ _=>⟨by simp,
      fun _ _=>by simp [ReciprocalSums.WeilPairing.Descent.boundary]⟩⟩
  | succ e=>
    let N:ℕ:=2^(e+1)
    have hn:Even N:=dyadic_even e
    choose r hr using fun i:I=>unit_divides (show 0<N from pow_pos (by decide) _)
      ((native hα hm hl).prim N (P i) (Q i))
    have p (g:Γ K) (i:I):N • G5.CTSk.actHom (stable α β) g (P (k g i))=N • P i:=
      by
        have hz:=hp g i
        rw [nsmul_sub] at hz
        exact sub_eq_zero.mp hz
    have q (g:Γ K) (i:I):N • G5.CTSk.actHom (stable α β) g (Q (k g i))=N • Q i:=
      by
        have hz:=hq g i
        rw [nsmul_sub] at hz
        exact sub_eq_zero.mp hz
    exact sum_split (r:=fun g h i=>(native hα hm hl).pair N
        (G5.CTSk.act (stable α β) g (P (k g i))-P i) (G5.CTSk.act (stable α β) g (G5.CTSk.act (stable α β) h (Q (k h (k g i)))-Q (k g i))))
      (fiber_killed hα hm hl hn hr p q) (fiber_loc hα hm hl hL P Q N r) hw
      (fiber_delta hα hm hl hn hk p q r)

include hα hm hl in
lemma divide (P:Geom α β) (n:ℕ) : ∃Q:Geom α β, ((2:ℕ)^n) • Q=P:=by
  induction n with
  | zero=>exact ⟨P,by rw [pow_zero,one_smul]⟩
  | succ n ih=>
    obtain ⟨Q,hQ⟩:=ih
    obtain ⟨R,hR⟩:=halve (emb_zero hα) (emb_zero hm) ((ι K).injective.ne hl) Q
    exact ⟨R,by rw [pow_succ,mul_smul,two_smul,hR,hQ]⟩

variable {S:Geom α β} {n:ℕ}
lemma shorter_pair (hc:((2:ℕ)^n) • S=0) (Q:Geom α β):
    pairing hα hm hl (n+1) S Q=pairing hα hm hl n S (Q+Q):=by
  cases n with
  | zero=>
    rw [pow_zero,one_smul] at hc
    subst S
    rw [pairing_flip,initial]
    have he:pairing hα hm hl 1 Q 0=1:=congrArg Additive.toMul ((native hα hm hl).at_null 2 Q)
    rw [he,inv_one]
  | succ n=>
    rw [pairing_flip,pairing_flip hα hm hl (n+1)]
    congr 1
    unfold pairing
    rw [pow_succ 2 (n+1)]
    exact congrArg Additive.toMul ((native hα hm hl).lower (dyadic_even n) hc Q)


end ReciprocalSums.CrossPrime.Triad.Duo
end
