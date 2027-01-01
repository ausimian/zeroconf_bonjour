module

public import Lynx
public import Erlang.lists
public import Elixir.Zeroconf.Bonjour.Wire.Header
public import Elixir.Zeroconf.Bonjour.Wire.Frame
public import Elixir.Zeroconf.Bonjour.Wire.Deframer
public import Elixir.Zeroconf.Bonjour.WireLawsTest

@[expose] public section

namespace DeframerProofs

private def bin (bs : List UInt8) : Lynx.Term :=
  .bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)

@[simp] private theorem is_binary_bin (bs : List UInt8) :
    Erlang.erlang.«is_binary/1» (bin bs) = .ok Lynx.Term.true := rfl

@[simp] private theorem byte_size_bin (bs : List UInt8) :
    Erlang.erlang.«byte_size/1» (bin bs) = .ok (.integer bs.length) := by
  simp [bin, Erlang.erlang.«byte_size/1», ByteArray.size]

private theorem binarySegment_all_bin (bs : List UInt8) :
    Lynx.Term.Bitstring.binarySegment (bin bs) (.atom "all") 8 = .ok (bin bs) :=
  Lynx.Term.Bitstring.binarySegment_aligned ⟨bs.toArray⟩

private theorem binarySegment_exact8 (ctx : List UInt8) (hctx : ctx.length = 8) :
    Lynx.Term.Bitstring.binarySegment (bin ctx) (.integer 8) 8 = .ok (bin ctx) := by
  have hctx_sz : (ByteArray.mk ctx.toArray).size = 8 := by simp [ByteArray.size, hctx]
  have hbits : 8 * 8 ≤ Lynx.Term.Bitstring.bitSize ⟨ctx.toArray⟩ 0 := by
    simp [Lynx.Term.Bitstring.bitSize, hctx_sz]
  have hlen : (Lynx.Term.Bitstring.toBits ⟨ctx.toArray⟩ 0).length = 64 := by
    rw [Lynx.Term.Bitstring.toBits_length_aligned, hctx_sz]
  simp [bin, Lynx.Term.Bitstring.binarySegment, hbits,
    List.take_of_length_le (show (Lynx.Term.Bitstring.toBits ⟨ctx.toArray⟩ 0).length ≤ 64 by omega),
    Lynx.Term.Bitstring.ofBits_toBits_aligned]

private theorem append_bin (a b : List UInt8) :
    Lynx.Term.Bitstring.append (bin a) (bin b) = .ok (bin (a ++ b)) := by
  simp [bin, Lynx.Term.Bitstring.append_bytes]

private theorem matchTail_aligned (bs : List UInt8) :
    Lynx.Term.Bitstring.matchTail (bin bs) (.atom "all") 8 = Bool.true := by
  simp only [bin, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize]
  by_cases h : (ByteArray.mk bs.toArray).size = 0 <;> simp [h]

private theorem matchBinary_prefix (bs : List UInt8) (n : Nat) (hle : n ≤ bs.length) :
    Lynx.Term.Bitstring.matchBinary (bin bs) (.integer n) 8 =
      some (bin (bs.take n), bin (bs.drop n)) := by
  have hsz : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
  have hbits : n * 8 ≤ Lynx.Term.Bitstring.bitSize ⟨bs.toArray⟩ 0 := by
    simp only [Lynx.Term.Bitstring.bitSize, hsz]
    by_cases h0 : bs.length = 0
    · omega
    · simp [h0]; omega
  simp [bin, Lynx.Term.Bitstring.matchBinary, hbits, show n * 8 / 8 = n by omega]

private theorem reverse1_list (xs : List Lynx.Term) :
    Erlang.lists.«reverse/1» (Lynx.Term.list xs) = .ok (Lynx.Term.list xs.reverse) := by
  cases xs with
  | nil => rfl
  | cons a xs1 =>
    cases xs1 with
    | nil => rfl
    | cons b xs2 =>
      cases xs2 with
      | nil => rfl
      | cons c xs3 =>
        change Erlang.lists.«reverse/2» (Lynx.Term.list (c :: xs3)) (Lynx.Term.list [b, a]) = _
        rw [Erlang.lists.«reverse/2_lists»]
        simp [List.reverse_cons, List.append_assoc]

private theorem matchInteger_signed_4_bytes (head tail : List UInt8) (hlen : head.length = 4) :
    let uval : Nat := head.foldl (fun v b => v * 256 + b.toNat) 0
    let sval : Int := if uval ≥ 2 ^ 31 then Int.ofNat uval - (2 : Int) ^ 32 else Int.ofNat uval
    Lynx.Term.Bitstring.matchInteger (bin (head ++ tail)) (.integer 32) 1 Bool.true Bool.false =
      some (.integer sval, bin tail) := by
  intro uval sval
  have h1 := Lynx.Term.Bitstring.matchInteger_bytes head tail
    (Lynx.Term.Bitstring.valid_aligned _) 32 (by omega)
  simp only [bin, Lynx.Term.Bitstring.matchInteger] at h1 ⊢
  have hbits : 32 ≤ (Lynx.Term.Bitstring.toBits ⟨(head ++ tail).toArray⟩ 0).length := by
    rw [Lynx.Term.Bitstring.toBits_length_aligned]; simp [ByteArray.size, hlen]; omega
  have h32 : Int.toNat 32 = 32 := rfl
  simp only [show (0 : Int) ≤ 32 by decide, show (1 : Nat) ≤ 1 by decide,
    show (1 : Nat) ≤ 256 by decide, h32, Nat.mul_one, hbits, and_self, ↓reduceIte] at h1 ⊢
  have hdec : Lynx.Term.Bitstring.decodeInteger
      ((Lynx.Term.Bitstring.toBits ⟨(head ++ tail).toArray⟩ 0).take 32) Bool.false = uval := by
    have hpair := Option.some.inj h1
    have hfst := (Prod.mk.inj hpair).1
    exact Int.ofNat.inj (Lynx.Term.integer.inj hfst)
  have hdrop : Lynx.Term.Bitstring.ofBits
      ((Lynx.Term.Bitstring.toBits ⟨(head ++ tail).toArray⟩ 0).drop 32) = bin tail :=
    (Prod.mk.inj (Option.some.inj h1)).2
  rw [hdec, hdrop]
  simp [sval, bin]

private theorem take_one_sync_ack_spec (bs : List UInt8) (max : Nat) :
    (∃ (ev : Lynx.Term) (rest : List UInt8),
      rest.length < bs.length ∧
      Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» (.atom "sync_ack") (bin bs) (.integer max) =
        .ok (.tuple #[.atom "ok", ev, .atom "frame", bin rest]) ∧
      ∀ tail : List UInt8,
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» (.atom "sync_ack") (bin (bs ++ tail)) (.integer max) =
          .ok (.tuple #[.atom "ok", ev, .atom "frame", bin (rest ++ tail)])) ∨
    Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» (.atom "sync_ack") (bin bs) (.integer max) =
      .ok (.tuple #[.atom "more", .atom "sync_ack", bin bs]) := by
  by_cases hlt4 : bs.length < 4
  · right
    have hlt4' : (bs.length : Int) < 4 := by omega
    simp [Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3», hlt4']
  · left
    let head := bs.take 4
    let r := bs.drop 4
    have hhead : head.length = 4 := by simp [head]; omega
    have hsplit : head ++ r = bs := List.take_append_drop 4 bs
    let uval : Nat := head.foldl (fun v b => v * 256 + b.toNat) 0
    let sval : Int := if uval ≥ 2 ^ 31 then Int.ofNat uval - (2 : Int) ^ 32 else Int.ofNat uval
    have hmi := matchInteger_signed_4_bytes head r hhead
    rw [hsplit] at hmi
    have hnot4 : ¬ (bs.length : Int) < 4 := by omega
    refine ⟨.tuple #[.atom "sync_ack", .integer sval], r, by simp [r]; omega, ?_, ?_⟩
    · simp [Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3», hnot4, hmi,
        matchTail_aligned, Lynx.Term.Bitstring.extract, sval, uval]
    · intro tail
      have hnot4_t : ¬ ((bs.length : Int) + (tail.length : Int)) < 4 := by omega
      have hmi_t := matchInteger_signed_4_bytes head (r ++ tail) hhead
      have hcat : head ++ (r ++ tail) = bs ++ tail := by rw [← List.append_assoc, hsplit]
      rw [hcat] at hmi_t
      simp [Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3», hnot4_t, hmi_t,
        matchTail_aligned, Lynx.Term.Bitstring.extract, sval, uval]

private theorem take_one_frame_spec (bs : List UInt8) (max : Nat) :
    (∃ (ev : Lynx.Term) (rest : List UInt8),
      rest.length < bs.length ∧
      Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» (.atom "frame") (bin bs) (.integer max) =
        .ok (.tuple #[.atom "ok", ev, .atom "frame", bin rest]) ∧
      ∀ tail : List UInt8,
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» (.atom "frame") (bin (bs ++ tail)) (.integer max) =
          .ok (.tuple #[.atom "ok", ev, .atom "frame", bin (rest ++ tail)])) ∨
    Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» (.atom "frame") (bin bs) (.integer max) =
      .ok (.tuple #[.atom "more", .atom "frame", bin bs]) ∨
    (∃ reason : Lynx.Term,
      Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» (.atom "frame") (bin bs) (.integer max) =
        .ok (.tuple #[.atom "error", reason]) ∧
      ∀ tail : List UInt8,
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» (.atom "frame") (bin (bs ++ tail)) (.integer max) =
          .ok (.tuple #[.atom "error", reason])) := by
  by_cases hlt28 : bs.length < 28
  · right; left
    have hlt28' : (bs.length : Int) < 28 := by omega
    simp [Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«take/1», hlt28']
  · let b0 := bs.take 4; let s0 := bs.drop 4
    let b1 := s0.take 4; let s1 := s0.drop 4
    let b2 := s1.take 4; let s2 := s1.drop 4
    let b3 := s2.take 4; let s3 := s2.drop 4
    let ctx := s3.take 8; let s4 := s3.drop 8
    let b4 := s4.take 4; let r := s4.drop 4
    have eq0 : b0 ++ s0 = bs := List.take_append_drop 4 bs
    have eq1 : b1 ++ s1 = s0 := List.take_append_drop 4 s0
    have eq2 : b2 ++ s2 = s1 := List.take_append_drop 4 s1
    have eq3 : b3 ++ s3 = s2 := List.take_append_drop 4 s2
    have eq4 : b4 ++ r = s4 := List.take_append_drop 4 s4
    let ver : Nat := b0.foldl (fun v b => v * 256 + b.toNat) 0
    let dlen : Nat := b1.foldl (fun v b => v * 256 + b.toNat) 0
    let flags : Nat := b2.foldl (fun v b => v * 256 + b.toNat) 0
    let op : Nat := b3.foldl (fun v b => v * 256 + b.toNat) 0
    let ridx : Nat := b4.foldl (fun v b => v * 256 + b.toNat) 0
    let hdrTerm : Lynx.Term :=
      .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
        (.atom "version", .integer ver),
        (.atom "datalen", .integer dlen),
        (.atom "ipc_flags", .integer flags),
        (.atom "op", .integer op),
        (.atom "client_context", bin ctx),
        (.atom "reg_index", .integer ridx)]
    have htake : Elixir.Zeroconf.Bonjour.Wire.Header.«take/1» (bin bs) =
        .ok (.tuple #[.atom "ok", hdrTerm, bin r]) := by
      have hnot28 : ¬ (bs.length : Int) < 28 := by omega
      have hmi0 : Lynx.Term.Bitstring.matchInteger (bin bs) (.integer 32) 1 Bool.false Bool.false =
          some (.integer ver, bin s0) := by
        have h := Lynx.Term.Bitstring.matchInteger_bytes b0 s0 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b0]; omega)
        simpa only [bin, eq0, ver] using h
      have hmi1 : Lynx.Term.Bitstring.matchInteger (bin s0) (.integer 32) 1 Bool.false Bool.false =
          some (.integer dlen, bin s1) := by
        have h := Lynx.Term.Bitstring.matchInteger_bytes b1 s1 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b1, s0]; omega)
        simpa only [bin, eq1, dlen] using h
      have hmi2 : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 32) 1 Bool.false Bool.false =
          some (.integer flags, bin s2) := by
        have h := Lynx.Term.Bitstring.matchInteger_bytes b2 s2 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b2, s1, s0]; omega)
        simpa only [bin, eq2, flags] using h
      have hmi3 : Lynx.Term.Bitstring.matchInteger (bin s2) (.integer 32) 1 Bool.false Bool.false =
          some (.integer op, bin s3) := by
        have h := Lynx.Term.Bitstring.matchInteger_bytes b3 s3 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b3, s2, s1, s0]; omega)
        simpa only [bin, eq3, op] using h
      have hmb : Lynx.Term.Bitstring.matchBinary (bin s3) (.integer 8) 8 = some (bin ctx, bin s4) :=
        matchBinary_prefix s3 8 (by simp [s3, s2, s1, s0]; omega)
      have hmi4 : Lynx.Term.Bitstring.matchInteger (bin s4) (.integer 32) 1 Bool.false Bool.false =
          some (.integer ridx, bin r) := by
        have h := Lynx.Term.Bitstring.matchInteger_bytes b4 r (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b4, s4, s3, s2, s1, s0]; omega)
        simpa only [bin, eq4, ridx] using h
      simp [Elixir.Zeroconf.Bonjour.Wire.Header.«take/1», hnot28, hmi0, hmi1, hmi2, hmi3, hmb, hmi4,
        matchTail_aligned, Lynx.Term.Bitstring.extract, hdrTerm]
    have htake_app : ∀ tail : List UInt8,
        Elixir.Zeroconf.Bonjour.Wire.Header.«take/1» (bin (bs ++ tail)) =
          .ok (.tuple #[.atom "ok", hdrTerm, bin (r ++ tail)]) := by
      intro tail
      have hnot28 : ¬ ((bs.length : Int) + (tail.length : Int)) < 28 := by omega
      have hmi0 : Lynx.Term.Bitstring.matchInteger (bin (bs ++ tail)) (.integer 32) 1 Bool.false Bool.false =
          some (.integer ver, bin (s0 ++ tail)) := by
        have h := Lynx.Term.Bitstring.matchInteger_bytes b0 (s0 ++ tail) (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b0]; omega)
        have hc : b0 ++ (s0 ++ tail) = bs ++ tail := by rw [← List.append_assoc, eq0]
        simpa only [bin, hc, ver] using h
      have hmi1 : Lynx.Term.Bitstring.matchInteger (bin (s0 ++ tail)) (.integer 32) 1 Bool.false Bool.false =
          some (.integer dlen, bin (s1 ++ tail)) := by
        have h := Lynx.Term.Bitstring.matchInteger_bytes b1 (s1 ++ tail) (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b1, s0]; omega)
        have hc : b1 ++ (s1 ++ tail) = s0 ++ tail := by rw [← List.append_assoc, eq1]
        simpa only [bin, hc, dlen] using h
      have hmi2 : Lynx.Term.Bitstring.matchInteger (bin (s1 ++ tail)) (.integer 32) 1 Bool.false Bool.false =
          some (.integer flags, bin (s2 ++ tail)) := by
        have h := Lynx.Term.Bitstring.matchInteger_bytes b2 (s2 ++ tail) (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b2, s1, s0]; omega)
        have hc : b2 ++ (s2 ++ tail) = s1 ++ tail := by rw [← List.append_assoc, eq2]
        simpa only [bin, hc, flags] using h
      have hmi3 : Lynx.Term.Bitstring.matchInteger (bin (s2 ++ tail)) (.integer 32) 1 Bool.false Bool.false =
          some (.integer op, bin (s3 ++ tail)) := by
        have h := Lynx.Term.Bitstring.matchInteger_bytes b3 (s3 ++ tail) (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b3, s2, s1, s0]; omega)
        have hc : b3 ++ (s3 ++ tail) = s2 ++ tail := by rw [← List.append_assoc, eq3]
        simpa only [bin, hc, op] using h
      have hmb : Lynx.Term.Bitstring.matchBinary (bin (s3 ++ tail)) (.integer 8) 8 =
          some (bin ctx, bin (s4 ++ tail)) := by
        have hs3_ge : 8 ≤ s3.length := by simp [s3, s2, s1, s0]; omega
        have h := matchBinary_prefix (s3 ++ tail) 8 (by simp; omega)
        have ht : (s3 ++ tail).take 8 = ctx := List.take_append_of_le_length hs3_ge
        have hd' : (s3 ++ tail).drop 8 = s4 ++ tail := List.drop_append_of_le_length hs3_ge
        rw [ht, hd'] at h; exact h
      have hmi4 : Lynx.Term.Bitstring.matchInteger (bin (s4 ++ tail)) (.integer 32) 1 Bool.false Bool.false =
          some (.integer ridx, bin (r ++ tail)) := by
        have h := Lynx.Term.Bitstring.matchInteger_bytes b4 (r ++ tail) (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b4, s4, s3, s2, s1, s0]; omega)
        have hc : b4 ++ (r ++ tail) = s4 ++ tail := by rw [← List.append_assoc, eq4]
        simpa only [bin, hc, ridx] using h
      simp [Elixir.Zeroconf.Bonjour.Wire.Header.«take/1», hnot28, hmi0, hmi1, hmi2, hmi3, hmb, hmi4,
        matchTail_aligned, Lynx.Term.Bitstring.extract, hdrTerm]
    by_cases hver : ver ≠ 1
    · right; right
      have hver' : (ver : Int) ≠ 1 := by omega
      refine ⟨.tuple #[.atom "invalid_version", .integer ver], ?_, ?_⟩
      · simp [Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3», htake, hdrTerm,
          Lynx.Term.getMapKeys, Elixir.Zeroconf.Bonjour.Wire.Header.«version/0», hver']
      · intro tail
        simp [Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3», htake_app tail, hdrTerm,
          Lynx.Term.getMapKeys, Elixir.Zeroconf.Bonjour.Wire.Header.«version/0», hver']
    · have hver1 : ver = 1 := by omega
      by_cases hbig : max < dlen
      · right; right
        have hbig' : (max : Int) < (dlen : Int) := by omega
        refine ⟨.atom "payload_too_large", ?_, ?_⟩
        · simp [Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3», htake, hdrTerm,
            Lynx.Term.getMapKeys, Elixir.Zeroconf.Bonjour.Wire.Header.«version/0», hver1, hbig']
        · intro tail
          simp [Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3», htake_app tail, hdrTerm,
            Lynx.Term.getMapKeys, Elixir.Zeroconf.Bonjour.Wire.Header.«version/0», hver1, hbig']
      · have hnot_big : ¬ (max : Int) < (dlen : Int) := by omega
        by_cases hshort : r.length < dlen
        · right; left
          have hshort' : (r.length : Int) < (dlen : Int) := by omega
          simp [Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3», htake, hdrTerm,
            Lynx.Term.getMapKeys, Elixir.Zeroconf.Bonjour.Wire.Header.«version/0», hver1,
            hnot_big, hshort']
        · left
          have hle_r : dlen ≤ r.length := by omega
          have hnot_short : ¬ (r.length : Int) < (dlen : Int) := by omega
          have hmb := matchBinary_prefix r dlen hle_r
          have hr_lt_bs : (r.drop dlen).length < bs.length := by
            simp [r, s4, s3, s2, s1, s0]; omega
          let ev : Lynx.Term := .tuple #[.atom "frame", hdrTerm, bin (r.take dlen)]
          refine ⟨ev, r.drop dlen, hr_lt_bs, ?_, ?_⟩
          · simp [Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3», htake, hdrTerm,
              Lynx.Term.getMapKeys, Elixir.Zeroconf.Bonjour.Wire.Header.«version/0», hver1,
              hnot_big, hnot_short, hmb, matchTail_aligned, Lynx.Term.Bitstring.extract, ev]
          · intro tail
            have hnot_short_t : ¬ ((r.length : Int) + (tail.length : Int)) < (dlen : Int) := by omega
            have hmb_t := matchBinary_prefix (r ++ tail) dlen (by simp; omega)
            have ht : (r ++ tail).take dlen = r.take dlen := List.take_append_of_le_length hle_r
            have hd' : (r ++ tail).drop dlen = r.drop dlen ++ tail := List.drop_append_of_le_length hle_r
            rw [ht, hd'] at hmb_t
            simp [Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3», htake_app tail, hdrTerm,
              Lynx.Term.getMapKeys, Elixir.Zeroconf.Bonjour.Wire.Header.«version/0», hver1,
              hnot_big, hnot_short_t, hmb_t, matchTail_aligned, Lynx.Term.Bitstring.extract, ev]

private theorem take_one_spec (mode : Lynx.Term)
    (hmode : mode = .atom "sync_ack" ∨ mode = .atom "frame")
    (bs : List UInt8) (max : Nat) :
    (∃ (ev next_mode : Lynx.Term) (rest : List UInt8),
      (next_mode = .atom "sync_ack" ∨ next_mode = .atom "frame") ∧
      rest.length < bs.length ∧
      Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» mode (bin bs) (.integer max) =
        .ok (.tuple #[.atom "ok", ev, next_mode, bin rest]) ∧
      ∀ tail : List UInt8,
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» mode (bin (bs ++ tail)) (.integer max) =
          .ok (.tuple #[.atom "ok", ev, next_mode, bin (rest ++ tail)])) ∨
    Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» mode (bin bs) (.integer max) =
      .ok (.tuple #[.atom "more", mode, bin bs]) ∨
    (∃ reason : Lynx.Term,
      Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» mode (bin bs) (.integer max) =
        .ok (.tuple #[.atom "error", reason]) ∧
      ∀ tail : List UInt8,
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» mode (bin (bs ++ tail)) (.integer max) =
          .ok (.tuple #[.atom "error", reason])) := by
  rcases hmode with rfl | rfl
  · rcases take_one_sync_ack_spec bs max with ⟨ev, rest, hlt, hok, happ⟩ | hmore
    · exact Or.inl ⟨ev, .atom "frame", rest, Or.inr rfl, hlt, hok, happ⟩
    · exact Or.inr (Or.inl hmore)
  · rcases take_one_frame_spec bs max with ⟨ev, rest, hlt, hok, happ⟩ | hmore | herr
    · exact Or.inl ⟨ev, .atom "frame", rest, Or.inr rfl, hlt, hok, happ⟩
    · exact Or.inr (Or.inl hmore)
    · exact Or.inr (Or.inr herr)

private theorem drain_spec (max : Nat) :
    ∀ n : Nat, ∀ mode : Lynx.Term, (mode = .atom "sync_ack" ∨ mode = .atom "frame") →
      ∀ bs : List UInt8, bs.length = n →
      (∃ (evs : List Lynx.Term) (next_mode : Lynx.Term) (rest : List UInt8),
        (next_mode = .atom "sync_ack" ∨ next_mode = .atom "frame") ∧
        ∀ acc : List Lynx.Term,
          Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin bs) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (evs ++ acc), next_mode, bin rest])) ∨
      (∃ (evs : List Lynx.Term) (reason : Lynx.Term),
        ∀ acc : List Lynx.Term,
          Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin bs) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (evs ++ acc), reason])) := by
  intro n
  refine Nat.strongRecOn n fun n ih mode hmode bs hlen => ?_
  rcases take_one_spec mode hmode bs max with
    ⟨ev, next_mode, rest, hnm, hlt, hok, _⟩ | hmore | ⟨reason, herr, _⟩
  · have hlt' : rest.length < n := by omega
    rcases ih rest.length hlt' next_mode hnm rest rfl with
      ⟨evs, nm2, rem, hnm2, hrem⟩ | ⟨evs, reason, herr⟩
    · left
      refine ⟨evs ++ [ev], nm2, rem, hnm2, fun acc => ?_⟩
      rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4»]
      simp only [hok, bind, Except.bind]
      change Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» next_mode (bin rest) (.integer max)
        (Lynx.Term.list (ev :: acc)) = _
      rw [hrem (ev :: acc)]
      simp only [List.append_assoc, List.singleton_append]
    · right
      refine ⟨evs ++ [ev], reason, fun acc => ?_⟩
      rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4»]
      simp only [hok, bind, Except.bind]
      change Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» next_mode (bin rest) (.integer max)
        (Lynx.Term.list (ev :: acc)) = _
      rw [herr (ev :: acc)]
      simp only [List.append_assoc, List.singleton_append]
  · left
    refine ⟨[], mode, bs, hmode, fun acc => ?_⟩
    rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4»]
    simp only [hmore, bind, Except.bind, pure, Except.pure, List.nil_append]
  · right
    refine ⟨[], reason, fun acc => ?_⟩
    rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4»]
    simp only [herr, bind, Except.bind, pure, Except.pure, List.nil_append]

private theorem drain_frag (max : Nat) (b : List UInt8) :
    ∀ n : Nat, ∀ mode : Lynx.Term, (mode = .atom "sync_ack" ∨ mode = .atom "frame") →
      ∀ a : List UInt8, a.length = n →
      ∀ acc : List Lynx.Term,
        (∃ (evs1 evs2 : List Lynx.Term) (m1 m2 : Lynx.Term) (r1 r2 : List UInt8),
          (m1 = .atom "sync_ack" ∨ m1 = .atom "frame") ∧
          Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin a) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (evs1 ++ acc), m1, bin r1]) ∧
          Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» m1 (bin (r1 ++ b)) (.integer max) (Lynx.Term.list []) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list evs2, m2, bin r2]) ∧
          Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (evs2 ++ evs1 ++ acc), m2, bin r2])) ∨
        (∃ (evs1 evs2 : List Lynx.Term) (m1 : Lynx.Term) (r1 : List UInt8) (reason : Lynx.Term),
          (m1 = .atom "sync_ack" ∨ m1 = .atom "frame") ∧
          Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin a) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (evs1 ++ acc), m1, bin r1]) ∧
          Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» m1 (bin (r1 ++ b)) (.integer max) (Lynx.Term.list []) =
            .ok (.tuple #[.atom "error", Lynx.Term.list evs2, reason]) ∧
          Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (evs2 ++ evs1 ++ acc), reason])) ∨
        (∃ (evs1 : List Lynx.Term) (reason : Lynx.Term),
          Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin a) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (evs1 ++ acc), reason]) ∧
          Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (evs1 ++ acc), reason])) := by
  intro n
  refine Nat.strongRecOn n fun n ih mode hmode a hlen acc => ?_
  rcases take_one_spec mode hmode a max with
    ⟨ev, next_mode, rest, hnm, hlt, hok, hok_app⟩ | hmore | ⟨reason, herr, herr_app⟩
  · have hlt' : rest.length < n := by omega
    have hstep_a :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin a) (.integer max) (Lynx.Term.list acc) =
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» next_mode (bin rest) (.integer max) (Lynx.Term.list (ev :: acc)) := by
      rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4»]
      simp only [hok, bind, Except.bind]
    have hstep_ab :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» next_mode (bin (rest ++ b)) (.integer max) (Lynx.Term.list (ev :: acc)) := by
      rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4»]
      simp only [hok_app b, bind, Except.bind]
    rcases ih rest.length hlt' next_mode hnm rest rfl (ev :: acc) with
      ⟨evs1, evs2, m1, m2, r1, r2, hm1, ha, hb, hab⟩ |
      ⟨evs1, evs2, m1, r1, reason, hm1, ha, hb, hab⟩ |
      ⟨evs1, reason, ha, hab⟩
    · left
      refine ⟨evs1 ++ [ev], evs2, m1, m2, r1, r2, hm1, ?_, hb, ?_⟩
      · rw [hstep_a, ha]; simp only [List.append_assoc, List.singleton_append]
      · rw [hstep_ab, hab]; simp only [List.append_assoc, List.singleton_append]
    · right; left
      refine ⟨evs1 ++ [ev], evs2, m1, r1, reason, hm1, ?_, hb, ?_⟩
      · rw [hstep_a, ha]; simp only [List.append_assoc, List.singleton_append]
      · rw [hstep_ab, hab]; simp only [List.append_assoc, List.singleton_append]
    · right; right
      refine ⟨evs1 ++ [ev], reason, ?_, ?_⟩
      · rw [hstep_a, ha]; simp only [List.append_assoc, List.singleton_append]
      · rw [hstep_ab, hab]; simp only [List.append_assoc, List.singleton_append]
  · have ha_more :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin a) (.integer max) (Lynx.Term.list acc) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list ([] ++ acc), mode, bin a]) := by
      rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4»]
      simp only [hmore, bind, Except.bind, pure, Except.pure, List.nil_append]
    rcases drain_spec max (a ++ b).length mode hmode (a ++ b) rfl with
      ⟨evs2, m2, r2, _, hrem⟩ | ⟨evs2, reason, herr⟩
    · left
      refine ⟨[], evs2, mode, m2, a, r2, hmode, ha_more, ?_, ?_⟩
      · simpa using hrem []
      · simpa using hrem acc
    · right; left
      refine ⟨[], evs2, mode, a, reason, hmode, ha_more, ?_, ?_⟩
      · simpa using herr []
      · simpa using herr acc
  · right; right
    refine ⟨[], reason, ?_, ?_⟩
    · rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4»]
      simp only [herr, bind, Except.bind, pure, Except.pure, List.nil_append]
    · rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4»]
      simp only [herr_app b, bind, Except.bind, pure, Except.pure, List.nil_append]

private def dfMap (mode : Lynx.Term) (data : List UInt8) (max : Nat) : Lynx.Term :=
  .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Deframer"),
    (.atom "mode", mode),
    (.atom "data", bin data),
    (.atom "max_payload_size", .integer max)]

private theorem update_dfMap_mode (mode next_mode : Lynx.Term) (init : List UInt8) (max : Nat) :
    Erlang.maps.«update/3» (.atom "mode") next_mode (dfMap mode init max) =
      .ok (dfMap next_mode init max) := by
  simp [dfMap, Erlang.maps.«update/3», Lynx.Term.mapPut]

private theorem update_dfMap_data (mode : Lynx.Term) (init rest : List UInt8) (max : Nat) :
    Erlang.maps.«update/3» (.atom "data") (bin rest) (dfMap mode init max) =
      .ok (dfMap mode rest max) := by
  simp [dfMap, Erlang.maps.«update/3», Lynx.Term.mapPut]

private theorem feed_eq_drain (mode : Lynx.Term)
    (hmode : mode = .atom "sync_ack" ∨ mode = .atom "frame")
    (init chunk : List UInt8) (max : Nat) :
    Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2» (dfMap mode init max) (bin chunk) =
      (do
        let res ← Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin (init ++ chunk)) (.integer max) Lynx.Term.nil
        match res with
        | .tuple ⟨[.atom "ok", rev, next_mode, rest]⟩ => do
          let evs ← Erlang.lists.«reverse/1» rev
          let m1 ← Erlang.maps.«update/3» (.atom "mode") next_mode (dfMap mode init max)
          let m2 ← Erlang.maps.«update/3» (.atom "data") rest m1
          pure (.tuple #[.atom "ok", evs, m2])
        | .tuple ⟨[.atom "error", rev, reason]⟩ => do
          let evs ← Erlang.lists.«reverse/1» rev
          pure (.tuple #[.atom "error", evs, reason])
        | other => Except.error (.error (.tuple #[.atom "case_clause", other]))) := by
  have hmem : Lynx.Term.isMember mode [.atom "sync_ack", .atom "frame"] = Lynx.Term.true := by
    rcases hmode with rfl | rfl <;> rfl
  have hkeys :
      Lynx.Term.getMapKeys
        [.atom "__struct__", .atom "data", .atom "max_payload_size", .atom "mode"]
        (dfMap mode init max) =
      [.atom "Elixir.Zeroconf.Bonjour.Wire.Deframer", bin init, .integer max, mode] := by
    simp [dfMap, Lynx.Term.getMapKeys]
  have his_map : Erlang.erlang.«is_map/1» (dfMap mode init max) = .ok Lynx.Term.true := rfl
  have hge0 : Erlang.erlang.«>=/2» (.integer max) (.integer 0) = .ok Lynx.Term.true := by
    simp
  simp only [Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2», hkeys, hmem, is_binary_bin, his_map,
    Erlang.erlang.«is_integer/1», hge0,
    Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.tryWith, Lynx.Term.true,
    Erlang.erlang.«=:=/2_self», binarySegment_all_bin, append_bin, Except.bind, bind, pure, Except.pure]
  rfl

theorem deframer_feed_total (mode initial max_size chunk : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_feed_total:requires/4»
        mode initial max_size chunk = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_feed_total:ensures/4»
        mode initial max_size chunk = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_feed_total:requires/4»] at requires
  rcases requires with ⟨⟨⟨⟨hmode_m, hinit_bin⟩, hchunk_bin⟩, hmax_int⟩, hmax0⟩
  have hmode : mode = .atom "sync_ack" ∨ mode = .atom "frame" := by
    by_cases h1 : mode = .atom "sync_ack"
    · exact Or.inl h1
    · exact Or.inr (hmode_m h1)
  cases initial <;> simp [Erlang.erlang.«is_binary/1»] at hinit_bin
  cases chunk <;> simp [Erlang.erlang.«is_binary/1»] at hchunk_bin
  cases max_size <;> simp [Erlang.erlang.«is_integer/1»] at hmax_int
  rename_i ibytes itr iv cbytes ctr cv m
  have hit0 : itr = 0 := by rcases itr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hinit_bin
  have hct0 : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hchunk_bin
  subst hit0; subst hct0
  simp at hmax0
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le hmax0
  rcases ibytes with ⟨⟨ibs⟩⟩
  rcases cbytes with ⟨⟨cbs⟩⟩
  have hfeed := feed_eq_drain mode hmode ibs cbs mn
  rcases drain_spec mn (ibs ++ cbs).length mode hmode (ibs ++ cbs) rfl with
    ⟨evs, nm, rest, hnm, hrem⟩ | ⟨evs, reason, herr⟩
  · have hdrain : Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin (ibs ++ cbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list evs, nm, bin rest]) := by simpa using hrem []
    have hfeed_ok :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2» (dfMap mode ibs mn) (bin cbs) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list evs.reverse, dfMap nm rest mn]) := by
      rw [hfeed, hdrain]
      simp [reverse1_list, update_dfMap_mode, update_dfMap_data]
    have hnm_mem : Lynx.Term.isMember nm [.atom "sync_ack", .atom "frame"] = Lynx.Term.true := by
      rcases hnm with rfl | rfl <;> rfl
    change Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_feed_total:ensures/4»
        mode (bin ibs) (.integer mn) (bin cbs) = .ok Lynx.Term.true
    have hrev_is_list : Erlang.erlang.«is_list/1» (Lynx.Term.list evs.reverse) = .ok Lynx.Term.true := by
      cases evs.reverse <;> rfl
    have hfeed_ok' :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2»
          (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Deframer"),
            (.atom "mode", mode), (.atom "data", bin ibs), (.atom "max_payload_size", .integer mn)])
          (bin cbs) =
        .ok (.tuple #[.atom "ok", Lynx.Term.list evs.reverse,
          .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Deframer"),
            (.atom "mode", nm), (.atom "data", bin rest), (.atom "max_payload_size", .integer mn)]]) :=
      hfeed_ok
    simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_feed_total:ensures/4»,
      hfeed_ok', Lynx.Term.getMapKeys, hrev_is_list]
    rcases hnm with rfl | rfl <;> simp
  · have hdrain : Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin (ibs ++ cbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list evs, reason]) := by simpa using herr []
    have hfeed_err :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2» (dfMap mode ibs mn) (bin cbs) =
          .ok (.tuple #[.atom "error", Lynx.Term.list evs.reverse, reason]) := by
      rw [hfeed, hdrain]
      simp [reverse1_list]
    change Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_feed_total:ensures/4»
        mode (bin ibs) (.integer mn) (bin cbs) = .ok Lynx.Term.true
    have hrev_is_list : Erlang.erlang.«is_list/1» (Lynx.Term.list evs.reverse) = .ok Lynx.Term.true := by
      cases evs.reverse <;> rfl
    have hfeed_err' :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2»
          (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Deframer"),
            (.atom "mode", mode), (.atom "data", bin ibs), (.atom "max_payload_size", .integer mn)])
          (bin cbs) =
        .ok (.tuple #[.atom "error", Lynx.Term.list evs.reverse, reason]) := hfeed_err
    simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_feed_total:ensures/4»,
      hfeed_err', hrev_is_list]

theorem deframer_chunk_invariance (mode initial max_size a b : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_chunk_invariance:requires/5»
        mode initial max_size a b = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_chunk_invariance:ensures/5»
        mode initial max_size a b = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_chunk_invariance:requires/5»] at requires
  rcases requires with ⟨⟨⟨⟨⟨hmode_m, hinit_bin⟩, ha_bin⟩, hb_bin⟩, hmax_int⟩, hmax0⟩
  have hmode : mode = .atom "sync_ack" ∨ mode = .atom "frame" := by
    by_cases h1 : mode = .atom "sync_ack"
    · exact Or.inl h1
    · exact Or.inr (hmode_m h1)
  cases initial <;> simp [Erlang.erlang.«is_binary/1»] at hinit_bin
  cases a <;> simp [Erlang.erlang.«is_binary/1»] at ha_bin
  cases b <;> simp [Erlang.erlang.«is_binary/1»] at hb_bin
  cases max_size <;> simp [Erlang.erlang.«is_integer/1»] at hmax_int
  rename_i ibytes itr iv abytes atr av bbytes btr bv m
  have hit0 : itr = 0 := by rcases itr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hinit_bin
  have hat0 : atr = 0 := by rcases atr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at ha_bin
  have hbt0 : btr = 0 := by rcases btr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hb_bin
  subst hit0; subst hat0; subst hbt0
  simp at hmax0
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le hmax0
  rcases ibytes with ⟨⟨ibs⟩⟩
  rcases abytes with ⟨⟨abs⟩⟩
  rcases bbytes with ⟨⟨bbs⟩⟩
  have hfeed_comb := feed_eq_drain mode hmode ibs (abs ++ bbs) mn
  have hfeed_a := feed_eq_drain mode hmode ibs abs mn
  have hassoc : ibs ++ (abs ++ bbs) = (ibs ++ abs) ++ bbs := (List.append_assoc ibs abs bbs).symm
  rw [hassoc] at hfeed_comb
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_chunk_invariance:ensures/5»
      mode (bin ibs) (.integer mn) (bin abs) (bin bbs) = .ok Lynx.Term.true
  have hdf_eq : .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Deframer"),
      (.atom "mode", mode), (.atom "data", bin ibs), (.atom "max_payload_size", .integer mn)] =
      dfMap mode ibs mn := rfl
  rcases drain_frag mn bbs (ibs ++ abs).length mode hmode (ibs ++ abs) rfl [] with
    ⟨evs1, evs2, m1, m2, r1, r2, hm1, ha, hb, hab⟩ |
    ⟨evs1, evs2, m1, r1, reason, hm1, ha, hb, hab⟩ |
    ⟨evs1, reason, ha, hab⟩
  · have ha' : Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin (ibs ++ abs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list evs1, m1, bin r1]) := by simpa using ha
    have hb' : Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» m1 (bin (r1 ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list evs2, m2, bin r2]) := by simpa using hb
    have hab' : Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin ((ibs ++ abs) ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list (evs2 ++ evs1), m2, bin r2]) := by simpa using hab
    have hf_comb :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2» (dfMap mode ibs mn) (bin (abs ++ bbs)) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list (evs2 ++ evs1).reverse, dfMap m2 r2 mn]) := by
      rw [hfeed_comb, hab']; simp [reverse1_list, update_dfMap_mode, update_dfMap_data]
    have hf_a :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2» (dfMap mode ibs mn) (bin abs) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list evs1.reverse, dfMap m1 r1 mn]) := by
      rw [hfeed_a, ha']; simp [reverse1_list, update_dfMap_mode, update_dfMap_data]
    have hf_b :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2» (dfMap m1 r1 mn) (bin bbs) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list evs2.reverse, dfMap m2 r2 mn]) := by
      rw [feed_eq_drain m1 hm1 r1 bbs mn, hb']; simp [reverse1_list, update_dfMap_mode, update_dfMap_data]
    simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_chunk_invariance:ensures/5»,
      hdf_eq, binarySegment_all_bin, append_bin, Except.bind, hf_comb, hf_a, hf_b,
      Erlang.erlang.«++/2_lists», List.reverse_append]
  · have ha' : Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin (ibs ++ abs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list evs1, m1, bin r1]) := by simpa using ha
    have hb' : Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» m1 (bin (r1 ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list evs2, reason]) := by simpa using hb
    have hab' : Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin ((ibs ++ abs) ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list (evs2 ++ evs1), reason]) := by simpa using hab
    have hf_comb :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2» (dfMap mode ibs mn) (bin (abs ++ bbs)) =
          .ok (.tuple #[.atom "error", Lynx.Term.list (evs2 ++ evs1).reverse, reason]) := by
      rw [hfeed_comb, hab']; simp [reverse1_list]
    have hf_a :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2» (dfMap mode ibs mn) (bin abs) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list evs1.reverse, dfMap m1 r1 mn]) := by
      rw [hfeed_a, ha']; simp [reverse1_list, update_dfMap_mode, update_dfMap_data]
    have hf_b :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2» (dfMap m1 r1 mn) (bin bbs) =
          .ok (.tuple #[.atom "error", Lynx.Term.list evs2.reverse, reason]) := by
      rw [feed_eq_drain m1 hm1 r1 bbs mn, hb']; simp [reverse1_list]
    simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_chunk_invariance:ensures/5»,
      hdf_eq, binarySegment_all_bin, append_bin, Except.bind, hf_comb, hf_a, hf_b,
      Erlang.erlang.«++/2_lists», List.reverse_append]
  · have ha' : Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin (ibs ++ abs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list evs1, reason]) := by simpa using ha
    have hab' : Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» mode (bin ((ibs ++ abs) ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list evs1, reason]) := by simpa using hab
    have hf_comb :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2» (dfMap mode ibs mn) (bin (abs ++ bbs)) =
          .ok (.tuple #[.atom "error", Lynx.Term.list evs1.reverse, reason]) := by
      rw [hfeed_comb, hab']; simp [reverse1_list]
    have hf_a :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2» (dfMap mode ibs mn) (bin abs) =
          .ok (.tuple #[.atom "error", Lynx.Term.list evs1.reverse, reason]) := by
      rw [hfeed_a, ha']; simp [reverse1_list]
    simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_chunk_invariance:ensures/5»,
      hdf_eq, binarySegment_all_bin, append_bin, Except.bind, hf_comb, hf_a]

/-! ## Trailing TLV non-desynchronisation theorem -/

private def u32BeBytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat ((n / 16777216) % 256),
   UInt8.ofNat ((n / 65536) % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat (n % 256)]

private def s32ToU32 (z : Int) : Nat :=
  if 0 ≤ z then z.toNat else (z + 2 ^ 32).toNat

private theorem ui8_ofNat_toNat (x : Nat) (hx : x < 256) : (UInt8.ofNat x).toNat = x := by
  change (BitVec.ofNat 8 x).toNat = x
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hx

private theorem u32BeBytes_foldl (n : Nat) (hn : n < 2 ^ 32) :
    (u32BeBytes n).foldl (fun value byte => value * 256 + byte.toNat) 0 = n := by
  simp only [u32BeBytes, List.foldl_cons, List.foldl_nil,
    ui8_ofNat_toNat ((n / 16777216) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 65536) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 256) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat (n % 256) (Nat.mod_lt _ (by decide))]
  omega

private theorem mod256_div_pow_mod2 (m k : Nat) (hk : k < 8) :
    (m % 256) / 2 ^ k % 2 = m / 2 ^ k % 2 := by
  have h256 : 256 = 2 ^ (8 - k) * 2 ^ k := by
    have hsum : 8 - k + k = 8 := by omega
    rw [← Nat.pow_add, hsum]
  have hdvd : 2 ∣ 2 ^ (8 - k) := by
    simpa using Nat.pow_dvd_pow 2 (show 1 ≤ 8 - k by omega)
  rw [h256, Nat.mod_mul_left_div_self, Nat.mod_mod_of_dvd _ hdvd]

private theorem ui8_msb_eq (x j : Nat) (hx : x < 256) (hj : j < 8) :
    (UInt8.ofNat x).toBitVec.getMsbD j = decide ((x / 2 ^ (7 - j)) % 2 = 1) := by
  simp only [BitVec.getMsbD, BitVec.getLsbD, show 8 - 1 - j = 7 - j by omega,
    hj, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  have hval : (UInt8.ofNat x).toBitVec.toNat = x := ui8_ofNat_toNat x hx
  rw [hval]

private theorem integerBits_big_32_eq_toBits (n : Nat) :
    Lynx.Term.Bitstring.integerBits (n : Int) 32 Bool.false =
      Lynx.Term.Bitstring.toBits ⟨(u32BeBytes n).toArray⟩ 0 := by
  apply List.ext_getElem
  · rw [Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.toBits_length_aligned]; rfl
  · intro i h1 _
    simp only [Lynx.Term.Bitstring.integerBits_length] at h1
    simp only [Lynx.Term.Bitstring.integerBits, Lynx.Term.Bitstring.toBits,
      List.getElem_map, List.getElem_range, Bool.false_eq_true, ↓reduceIte]
    have hidx : i / 8 < (ByteArray.mk (u32BeBytes n).toArray).size := by change i / 8 < 4; omega
    rw [getElem!_pos _ (i / 8) hidx, ← Int.natCast_shiftRight]
    have hmod : (((n >>> (32 - 1 - i) : Nat) : Int) % 2 == 1) =
        decide ((n / 2 ^ (31 - i)) % 2 = 1) := by
      rw [show 32 - 1 - i = 31 - i by omega, Nat.shiftRight_eq_div_pow]
      change ((Int.ofNat (n / 2 ^ (31 - i) % 2)) == Int.ofNat 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨Int.ofNat.inj, congrArg Int.ofNat⟩
    rw [hmod]
    have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
    have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have hk : 7 - i % 8 < 8 := by omega
    rcases hq with hq | hq | hq | hq
    · have hpow : 31 - i = 24 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u32BeBytes, List.getElem_toArray, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (16777216 : Nat) = 2 ^ 24 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 31 - i = 16 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u32BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (65536 : Nat) = 2 ^ 16 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 31 - i = 8 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u32BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 31 - i = 7 - i % 8 := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u32BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk, hpow]

private theorem integerSegment_u32_big (n : Nat) :
    Lynx.Term.Bitstring.integerSegment (.integer n) (.integer 32) 1 Bool.false =
      .ok (bin (u32BeBytes n)) := by
  simp only [Lynx.Term.Bitstring.integerSegment, bin]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (n : Int) 32 Bool.false)) = _
  rw [integerBits_big_32_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]

private theorem int_shift_add_pow32 (z : Int) (k : Nat) (hk : k < 32) :
    (z + (2 : Int) ^ 32) >>> k % 2 = z >>> k % 2 := by
  rw [Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
  have hpow_nat : (2 : Nat) ^ 32 = 2 ^ (32 - k) * 2 ^ k := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpow : (2 : Int) ^ 32 = ((2 : Nat) ^ (32 - k) : Int) * ((2 : Nat) ^ k : Int) := by
    exact_mod_cast hpow_nat
  have hpos : ((2 : Nat) ^ k : Int) ≠ 0 := by
    have hgt : 0 < (2 : Nat) ^ k := Nat.pow_pos (by decide)
    exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hgt)
  have hediv : (z + (2 : Int) ^ 32) / ((2 : Nat) ^ k : Int) =
      z / ((2 : Nat) ^ k : Int) + ((2 : Nat) ^ (32 - k) : Int) := by
    rw [hpow, Int.add_mul_ediv_right _ _ hpos]
  have hdvd2 : (2 : Int) ∣ ((2 : Nat) ^ (32 - k) : Int) :=
    Int.ofNat_dvd.mpr (by simpa using Nat.pow_dvd_pow 2 (show 1 ≤ 32 - k by omega))
  change (z + (2 : Int) ^ 32) / ((2 : Nat) ^ k : Int) % 2 = z / ((2 : Nat) ^ k : Int) % 2
  rw [hediv]
  obtain ⟨q, hq⟩ := hdvd2
  rw [hq]; omega

private theorem integerSegment_s32_big (z : Int) (hlo : -2147483648 ≤ z) (hhi : z ≤ 2147483647) :
    Lynx.Term.Bitstring.integerSegment (.integer z) (.integer 32) 1 Bool.false =
      .ok (bin (u32BeBytes (s32ToU32 z))) := by
  have hbits_eq :
      Lynx.Term.Bitstring.integerBits z 32 Bool.false =
        Lynx.Term.Bitstring.integerBits ((s32ToU32 z : Nat) : Int) 32 Bool.false := by
    apply List.ext_getElem
    · simp [Lynx.Term.Bitstring.integerBits_length]
    · intro i h1 _
      simp only [Lynx.Term.Bitstring.integerBits_length] at h1
      simp only [Lynx.Term.Bitstring.integerBits, List.getElem_map, List.getElem_range,
        Bool.false_eq_true, ↓reduceIte]
      have heq_shift : z >>> (32 - 1 - i) % 2 = ((s32ToU32 z : Nat) : Int) >>> (32 - 1 - i) % 2 := by
        by_cases h0 : 0 ≤ z
        · have hz : ((s32ToU32 z : Nat) : Int) = z := by simp [s32ToU32, h0]; omega
          rw [hz]
        · have hz : ((s32ToU32 z : Nat) : Int) = z + (2 : Int) ^ 32 := by simp [s32ToU32, h0]; omega
          rw [hz, int_shift_add_pow32 z (32 - 1 - i) (by omega)]
      simp [heq_shift]
  simp only [Lynx.Term.Bitstring.integerSegment, bin]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits z 32 Bool.false)) = _
  rw [hbits_eq, integerBits_big_32_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]

private theorem matchInteger_s32_big (z : Int) (tail : List UInt8)
    (hlo : -2147483648 ≤ z) (hhi : z ≤ 2147483647) :
    Lynx.Term.Bitstring.matchInteger (bin (u32BeBytes (s32ToU32 z) ++ tail)) (.integer 32) 1
      Bool.true Bool.false = some (.integer z, bin tail) := by
  have hu_lt : s32ToU32 z < 2 ^ 32 := by simp [s32ToU32]; split <;> omega
  have h1 := matchInteger_signed_4_bytes (u32BeBytes (s32ToU32 z)) tail (by simp [u32BeBytes])
  rw [u32BeBytes_foldl (s32ToU32 z) hu_lt] at h1
  by_cases h0 : 0 ≤ z
  · have hge : ¬ (s32ToU32 z ≥ 2 ^ 31) := by simp [s32ToU32, h0]; omega
    have hz : ((s32ToU32 z : Nat) : Int) = z := by simp [s32ToU32, h0]; omega
    simpa [hge, hz] using h1
  · have hge : s32ToU32 z ≥ 2 ^ 31 := by simp [s32ToU32, h0]; omega
    have hz : ((s32ToU32 z : Nat) : Int) - 4294967296 = z := by simp [s32ToU32, h0]; omega
    simpa [hge, hz] using h1

private theorem integerSegment_u32_0 :
    Lynx.Term.Bitstring.integerSegment (.integer 0) (.integer 32) 1 Bool.false =
      .ok (bin (u32BeBytes 0)) := rfl

private theorem integerSegment_u32_1 :
    Lynx.Term.Bitstring.integerSegment (.integer 1) (.integer 32) 1 Bool.false =
      .ok (bin (u32BeBytes 1)) := rfl

private theorem integerSegment_u32_73 :
    Lynx.Term.Bitstring.integerSegment (.integer 73) (.integer 32) 1 Bool.false =
      .ok (bin (u32BeBytes 73)) := rfl

private theorem wrap_frame_bytes_73 (ipc_f : Nat) (ctx body : List UInt8)
    (hipc : ipc_f < 2 ^ 32) (hctx : ctx.length = 8) (hbody : body.length < 2 ^ 32) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5»
      (.integer 73) (.integer ipc_f) (bin ctx) (.integer 0) (bin body) =
      .ok (.tuple #[.atom "ok",
        bin ((u32BeBytes 1 ++ u32BeBytes body.length ++ u32BeBytes ipc_f ++ u32BeBytes 73 ++ ctx ++ u32BeBytes 0) ++ body)]) := by
  have hctx_seg := binarySegment_exact8 ctx hctx
  have hipcmax : (ipc_f : Int) ≤ 4294967295 := by omega
  have hpmax : (body.length : Int) ≤ 4294967295 := by omega
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«version/0»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«encode/1»,
    Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin, byte_size_bin,
    hipcmax, hctx, hpmax, integerSegment_u32_big, integerSegment_u32_0, integerSegment_u32_1,
    integerSegment_u32_73, hctx_seg, binarySegment_all_bin, append_bin, Except.bind, List.append_assoc]

private theorem encode_async_error_bytes (fn in_ ipc_f : Nat) (ez : Int) (ctx tlvs : List UInt8)
    (hf : fn < 2 ^ 32) (hi : in_ < 2 ^ 32) (hipc : ipc_f < 2 ^ 32)
    (helo : -2147483648 ≤ ez) (hehi : ez ≤ 2147483647)
    (hctx : ctx.length = 8) (hlen : 18 + tlvs.length < 2 ^ 32) :
    let payload : List UInt8 :=
      u32BeBytes fn ++ u32BeBytes in_ ++ u32BeBytes (s32ToU32 ez) ++ [0, 0, 0, 0, 0, 0] ++ tlvs
    let hdrBytes : List UInt8 :=
      u32BeBytes 1 ++ u32BeBytes payload.length ++ u32BeBytes ipc_f ++ u32BeBytes 73 ++ ctx ++ u32BeBytes 0
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply/5»
      (.tuple #[.atom "async_error", .map [(.atom "flags", .integer fn),
        (.atom "interface_index", .integer in_),
        (.atom "error", .integer ez)]])
      (bin ctx) (.integer 0) (.integer ipc_f) (bin tlvs) =
      .ok (.tuple #[.atom "ok", bin (hdrBytes ++ payload)]) := by
  intro payload hdrBytes
  have hplen : payload.length = 18 + tlvs.length := by simp [payload, u32BeBytes]; omega
  have hfmax : (fn : Int) ≤ 4294967295 := by omega
  have himax : (in_ : Int) ≤ 4294967295 := by omega
  have hz8 : Lynx.Term.Bitstring.integerSegment (.integer 0) (.integer 8) 1 Bool.false = .ok (bin [0]) := rfl
  have hz16 : Lynx.Term.Bitstring.integerSegment (.integer 0) (.integer 16) 1 Bool.false = .ok (bin [0, 0]) := rfl
  have hs32 := integerSegment_s32_big ez helo hehi
  have hbody_enc :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»
        (.tuple #[.atom "async_error", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_),
          (.atom "error", .integer ez)]]) =
      .ok (.tuple #[.atom "ok", .integer 73,
        bin (u32BeBytes fn ++ u32BeBytes in_ ++ u32BeBytes (s32ToU32 ez) ++ [0, 0, 0, 0, 0, 0])]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1»,
      hfmax, himax, helo, hehi, integerSegment_u32_big, hs32, hz8, hz16,
      append_bin, Except.bind, List.append_assoc]
  have hwrap := wrap_frame_bytes_73 ipc_f ctx payload hipc hctx (by omega)
  have hcat_p : (u32BeBytes fn ++ u32BeBytes in_ ++ u32BeBytes (s32ToU32 ez) ++ [0, 0, 0, 0, 0, 0]) ++ tlvs = payload := rfl
  simp only [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply/5», is_binary_bin, hbody_enc,
    binarySegment_all_bin, append_bin, Except.bind, bind, Lynx.Term.true, hcat_p]
  exact hwrap

private theorem take_one_wrapped_frame (ipc_f : Nat) (ctx payload tail : List UInt8)
    (hipc : ipc_f < 2 ^ 32) (hctx : ctx.length = 8) (hplen : payload.length ≤ 16777216) :
    let hdrBytes : List UInt8 :=
      u32BeBytes 1 ++ u32BeBytes payload.length ++ u32BeBytes ipc_f ++ u32BeBytes 73 ++ ctx ++ u32BeBytes 0
    let hdrTerm : Lynx.Term :=
      .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
        (.atom "version", .integer 1),
        (.atom "datalen", .integer payload.length),
        (.atom "ipc_flags", .integer ipc_f),
        (.atom "op", .integer 73),
        (.atom "client_context", bin ctx),
        (.atom "reg_index", .integer 0)]
    Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» (.atom "frame")
      (bin (hdrBytes ++ payload ++ tail)) (.integer 16777216) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "frame", hdrTerm, bin payload], .atom "frame", bin tail]) := by
  intro hdrBytes hdrTerm
  let rest := payload ++ tail
  let s4 : List UInt8 := u32BeBytes 0 ++ rest
  let s3 : List UInt8 := ctx ++ s4
  let s2 : List UInt8 := u32BeBytes 73 ++ s3
  let s1 : List UInt8 := u32BeBytes ipc_f ++ s2
  let s0 : List UInt8 := u32BeBytes payload.length ++ s1
  let joined : List UInt8 := u32BeBytes 1 ++ s0
  have hjoin : hdrBytes ++ payload ++ tail = joined := by
    simp [hdrBytes, joined, s0, s1, s2, s3, s4, rest, List.append_assoc]
  rw [hjoin]
  have hnot28 : ¬ (joined.length : Int) < 28 := by
    simp [joined, s0, s1, s2, s3, s4, u32BeBytes, hctx]; omega
  have hmi0 : Lynx.Term.Bitstring.matchInteger (bin joined) (.integer 32) 1 Bool.false Bool.false =
      some (.integer 1, bin s0) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes 1) s0 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl 1 (by decide)] at h; exact h
  have hmi1 : Lynx.Term.Bitstring.matchInteger (bin s0) (.integer 32) 1 Bool.false Bool.false =
      some (.integer payload.length, bin s1) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes payload.length) s1 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl payload.length (by omega)] at h; exact h
  have hmi2 : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 32) 1 Bool.false Bool.false =
      some (.integer ipc_f, bin s2) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes ipc_f) s2 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl ipc_f hipc] at h; exact h
  have hmi3 : Lynx.Term.Bitstring.matchInteger (bin s2) (.integer 32) 1 Bool.false Bool.false =
      some (.integer 73, bin s3) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes 73) s3 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl 73 (by decide)] at h; exact h
  have hmb : Lynx.Term.Bitstring.matchBinary (bin s3) (.integer 8) 8 = some (bin ctx, bin s4) := by
    have h := matchBinary_prefix s3 8 (by simp [s3, hctx])
    have ht : s3.take 8 = ctx := by
      rw [show s3 = ctx ++ s4 from rfl, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hd' : s3.drop 8 = s4 := by
      rw [show s3 = ctx ++ s4 from rfl, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [ht, hd'] at h; exact h
  have hmi4 : Lynx.Term.Bitstring.matchInteger (bin s4) (.integer 32) 1 Bool.false Bool.false =
      some (.integer 0, bin rest) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes 0) rest (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl 0 (by decide)] at h; exact h
  have hmb_p : Lynx.Term.Bitstring.matchBinary (bin rest) (.integer payload.length) 8 =
      some (bin payload, bin tail) := by
    have h := matchBinary_prefix rest payload.length (by simp [rest])
    have ht : rest.take payload.length = payload := by
      rw [show rest = payload ++ tail from rfl, List.take_append_of_le_length (Nat.le_refl _),
        List.take_length]
    have hd' : rest.drop payload.length = tail := by
      rw [show rest = payload ++ tail from rfl, List.drop_append_of_le_length (Nat.le_refl _),
        List.drop_length, List.nil_append]
    rw [ht, hd'] at h; exact h
  have hnot_big : ¬ (16777216 : Int) < (payload.length : Int) := by omega
  have hnot_short : ¬ (rest.length : Int) < (payload.length : Int) := by simp [rest]; omega
  simp [Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«take/1»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«version/0»,
    hnot28, hmi0, hmi1, hmi2, hmi3, hmb, hmi4, matchTail_aligned, Lynx.Term.Bitstring.extract,
    hdrTerm, Lynx.Term.getMapKeys, hnot_big, hnot_short, hmb_p]

theorem deframer_trailing_tlvs_do_not_desync (ctx1 ctx2 flags ifi err1 err2 trailing_tlvs : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_trailing_tlvs_do_not_desync:requires/7»
        ctx1 ctx2 flags ifi err1 err2 trailing_tlvs = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_trailing_tlvs_do_not_desync:ensures/7»
        ctx1 ctx2 flags ifi err1 err2 trailing_tlvs = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_trailing_tlvs_do_not_desync:requires/7»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1b, hc1sz⟩, hc2b⟩, hc2sz⟩, hf⟩, hf0⟩, hfmax⟩,
    hi⟩, hi0⟩, himax⟩, he1⟩, he1lo⟩, he1hi⟩, he2⟩, he2lo⟩, he2hi⟩, htb⟩, hlen⟩
  cases ctx1 <;> simp [Erlang.erlang.«is_binary/1»] at hc1b
  cases ctx2 <;> simp [Erlang.erlang.«is_binary/1»] at hc2b
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases err1 <;> simp [Erlang.erlang.«is_integer/1»] at he1
  cases err2 <;> simp [Erlang.erlang.«is_integer/1»] at he2
  cases trailing_tlvs <;> simp [Erlang.erlang.«is_binary/1»] at htb
  rename_i c1bytes c1tr c1v c2bytes c2tr c2v f ifv e1z e2z tbytes ttr tv
  have hc1tr : c1tr = 0 := by rcases c1tr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hc1b
  have hc2tr : c2tr = 0 := by rcases c2tr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hc2b
  have httr : ttr = 0 := by rcases ttr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at htb
  subst hc1tr; subst hc2tr; subst httr
  simp at hf0 hfmax hi0 himax he1lo he1hi he2lo he2hi
  simp [Erlang.erlang.«byte_size/1»] at hc1sz hc2sz hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  rcases c1bytes with ⟨⟨c1⟩⟩
  rcases c2bytes with ⟨⟨c2⟩⟩
  rcases tbytes with ⟨⟨tb⟩⟩
  have hc1len : c1.length = 8 := by simp [ByteArray.size] at hc1sz; omega
  have hc2len : c2.length = 8 := by simp [ByteArray.size] at hc2sz; omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have h18_le : 18 + tb.length ≤ 16777216 := by simp [ByteArray.size] at hlen; omega
  let p1 : List UInt8 :=
    u32BeBytes fn ++ u32BeBytes in_ ++ u32BeBytes (s32ToU32 e1z) ++ [0, 0, 0, 0, 0, 0] ++ tb
  let p2 : List UInt8 :=
    u32BeBytes fn ++ u32BeBytes in_ ++ u32BeBytes (s32ToU32 e2z) ++ [0, 0, 0, 0, 0, 0] ++ []
  let h1b : List UInt8 :=
    u32BeBytes 1 ++ u32BeBytes p1.length ++ u32BeBytes 2 ++ u32BeBytes 73 ++ c1 ++ u32BeBytes 0
  let h2b : List UInt8 :=
    u32BeBytes 1 ++ u32BeBytes p2.length ++ u32BeBytes 0 ++ u32BeBytes 73 ++ c2 ++ u32BeBytes 0
  have hp1_len : p1.length ≤ 16777216 := by simp [p1, u32BeBytes]; omega
  have hp2_len : p2.length ≤ 16777216 := by simp [p2, u32BeBytes]
  have henc1 :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply/5»
        (.tuple #[.atom "async_error", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_),
          (.atom "error", .integer e1z)]])
        (bin c1) (.integer 0) (.integer 2) (bin tb) =
        .ok (.tuple #[.atom "ok", bin (h1b ++ p1)]) :=
    encode_async_error_bytes fn in_ 2 e1z c1 tb hf_lt hi_lt (by decide) he1lo he1hi hc1len (by omega)
  have henc2 :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply/5»
        (.tuple #[.atom "async_error", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_),
          (.atom "error", .integer e2z)]])
        (bin c2) (.integer 0) (.integer 0) (bin []) =
        .ok (.tuple #[.atom "ok", bin (h2b ++ p2)]) :=
    encode_async_error_bytes fn in_ 0 e2z c2 [] hf_lt hi_lt (by decide) he2lo he2hi hc2len (by decide)
  let h1t : Lynx.Term :=
    .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
      (.atom "version", .integer 1),
      (.atom "datalen", .integer p1.length),
      (.atom "ipc_flags", .integer 2),
      (.atom "op", .integer 73),
      (.atom "client_context", bin c1),
      (.atom "reg_index", .integer 0)]
  let h2t : Lynx.Term :=
    .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
      (.atom "version", .integer 1),
      (.atom "datalen", .integer p2.length),
      (.atom "ipc_flags", .integer 0),
      (.atom "op", .integer 73),
      (.atom "client_context", bin c2),
      (.atom "reg_index", .integer 0)]
  have htake1 :
      Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» (.atom "frame")
        (bin (h1b ++ p1 ++ (h2b ++ p2))) (.integer 16777216) =
        .ok (.tuple #[.atom "ok", .tuple #[.atom "frame", h1t, bin p1], .atom "frame", bin (h2b ++ p2)]) :=
    take_one_wrapped_frame 2 c1 p1 (h2b ++ p2) (by decide) hc1len hp1_len
  have htake2 :
      Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» (.atom "frame")
        (bin (h2b ++ p2 ++ [])) (.integer 16777216) =
        .ok (.tuple #[.atom "ok", .tuple #[.atom "frame", h2t, bin p2], .atom "frame", bin []]) :=
    take_one_wrapped_frame 0 c2 p2 [] (by decide) hc2len hp2_len
  have htake_nil :
      Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3» (.atom "frame") (bin []) (.integer 16777216) =
        .ok (.tuple #[.atom "more", .atom "frame", bin []]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Deframer.«take_one/3»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«take/1»]
  have hdrain_both :
      Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» (.atom "frame")
        (bin ((h1b ++ p1) ++ (h2b ++ p2))) (.integer 16777216) Lynx.Term.nil =
      .ok (.tuple #[.atom "ok",
        Lynx.Term.list [.tuple #[.atom "frame", h2t, bin p2], .tuple #[.atom "frame", h1t, bin p1]],
        .atom "frame", bin []]) := by
    rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4», htake1]
    simp only [bind, Except.bind]
    rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4»]
    have ha2 : h2b ++ p2 = h2b ++ p2 ++ [] := by simp
    rw [ha2, htake2]
    simp only [bind, Except.bind]
    rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4», htake_nil]
    rfl
  have hdec1 :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply/2» h1t (bin p1) =
        .ok (.tuple #[.atom "ok", .tuple #[.atom "async_error",
          .map [(.atom "flags", .integer fn), (.atom "interface_index", .integer in_),
            (.atom "error", .integer e1z)]]]) := by
    let t2 : List UInt8 := [0, 0, 0, 0, 0, 0] ++ tb
    let t1 : List UInt8 := u32BeBytes (s32ToU32 e1z) ++ t2
    let t0 : List UInt8 := u32BeBytes in_ ++ t1
    have hp1_eq : p1 = u32BeBytes fn ++ t0 := by simp [p1, t0, t1, t2, List.append_assoc]
    have hm0 : Lynx.Term.Bitstring.matchInteger (bin p1) (.integer 32) 1 Bool.false Bool.false =
        some (.integer fn, bin t0) := by
      rw [hp1_eq]
      have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes fn) t0 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
      rw [u32BeBytes_foldl fn hf_lt] at h; exact h
    have hm1 : Lynx.Term.Bitstring.matchInteger (bin t0) (.integer 32) 1 Bool.false Bool.false =
        some (.integer in_, bin t1) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes in_) t1 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
      rw [u32BeBytes_foldl in_ hi_lt] at h; exact h
    have hm2 := matchInteger_s32_big e1z t2 he1lo he1hi
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply/2»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2»,
      h1t, Lynx.Term.getMapKeys, hm0, hm1, t1, hm2, matchTail_aligned, Lynx.Term.Bitstring.extract]
  have hdec2 :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply/2» h2t (bin p2) =
        .ok (.tuple #[.atom "ok", .tuple #[.atom "async_error",
          .map [(.atom "flags", .integer fn), (.atom "interface_index", .integer in_),
            (.atom "error", .integer e2z)]]]) := by
    let t2 : List UInt8 := [0, 0, 0, 0, 0, 0] ++ []
    let t1 : List UInt8 := u32BeBytes (s32ToU32 e2z) ++ t2
    let t0 : List UInt8 := u32BeBytes in_ ++ t1
    have hp2_eq : p2 = u32BeBytes fn ++ t0 := by simp [p2, t0, t1, t2, List.append_assoc]
    have hm0 : Lynx.Term.Bitstring.matchInteger (bin p2) (.integer 32) 1 Bool.false Bool.false =
        some (.integer fn, bin t0) := by
      rw [hp2_eq]
      have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes fn) t0 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
      rw [u32BeBytes_foldl fn hf_lt] at h; exact h
    have hm1 : Lynx.Term.Bitstring.matchInteger (bin t0) (.integer 32) 1 Bool.false Bool.false =
        some (.integer in_, bin t1) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes in_) t1 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
      rw [u32BeBytes_foldl in_ hi_lt] at h; exact h
    have hm2 := matchInteger_s32_big e2z t2 he2lo he2hi
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply/2»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2»,
      h2t, Lynx.Term.getMapKeys, hm0, hm1, t1, hm2, matchTail_aligned, Lynx.Term.Bitstring.extract]
  have hfeed := feed_eq_drain (.atom "frame") (Or.inr rfl) [] ((h1b ++ p1) ++ (h2b ++ p2)) 16777216
  simp only [List.nil_append] at hfeed
  have hfeed_ok :
      Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed/2»
        (dfMap (.atom "frame") [] 16777216) (bin ((h1b ++ p1) ++ (h2b ++ p2))) =
      .ok (.tuple #[.atom "ok",
        Lynx.Term.list [.tuple #[.atom "frame", h1t, bin p1], .tuple #[.atom "frame", h2t, bin p2]],
        dfMap (.atom "frame") [] 16777216]) := by
    rw [hfeed]
    have hdrain_nat :
        Elixir.Zeroconf.Bonjour.Wire.Deframer.«drain/4» (.atom "frame")
          (bin ((h1b ++ p1) ++ (h2b ++ p2))) (.integer (16777216 : Nat)) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok",
          Lynx.Term.list [.tuple #[.atom "frame", h2t, bin p2], .tuple #[.atom "frame", h1t, bin p1]],
          .atom "frame", bin []]) := hdrain_both
    rw [hdrain_nat]
    simp [update_dfMap_mode, update_dfMap_data, Erlang.lists.«reverse/1»]
  have hfeed_dec :
      Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed_decoded/2»
        (dfMap (.atom "frame") [] 16777216) (bin ((h1b ++ p1) ++ (h2b ++ p2))) =
      .ok (.tuple #[.atom "ok",
        Lynx.Term.list [
          .tuple #[.atom "reply", h1t, .tuple #[.atom "async_error",
            .map [(.atom "flags", .integer fn), (.atom "interface_index", .integer in_),
              (.atom "error", .integer e1z)]]],
          .tuple #[.atom "reply", h2t, .tuple #[.atom "async_error",
            .map [(.atom "flags", .integer fn), (.atom "interface_index", .integer in_),
              (.atom "error", .integer e2z)]]]],
        dfMap (.atom "frame") [] 16777216]) := by
    rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«feed_decoded/2», hfeed_ok]
    simp only [bind, Except.bind]
    rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«decode_events/2»]
    simp only [hdec1, bind, Except.bind]
    rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«decode_events/2»]
    simp only [hdec2, bind, Except.bind]
    rw [Elixir.Zeroconf.Bonjour.Wire.Deframer.«decode_events/2»]
    rfl
  have hnew : Elixir.Zeroconf.Bonjour.Wire.Deframer.«new/2» (.atom "frame") (.integer 16777216) =
      .ok (dfMap (.atom "frame") [] 16777216) := by
    rfl
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_trailing_tlvs_do_not_desync:ensures/7»
      (bin c1) (bin c2) (.integer fn) (.integer in_) (.integer e1z) (.integer e2z) (bin tb) = .ok Lynx.Term.true
  have hbin_nil : Lynx.Term.bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _) = bin [] := rfl
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«deframer_trailing_tlvs_do_not_desync:ensures/7»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_trailing_tlvs/0», hbin_nil,
    pure, Except.pure, bind, Except.bind,
    henc1, henc2, binarySegment_all_bin, append_bin, hnew, hfeed_dec]
  simp [dfMap, h1t, h2t, Lynx.Term.getMapKeys, bin]
  rfl

end DeframerProofs
