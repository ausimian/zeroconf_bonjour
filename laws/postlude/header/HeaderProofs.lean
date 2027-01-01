module

public import Lynx
public import Elixir.Zeroconf.Bonjour.Wire.Header
public import Elixir.Zeroconf.Bonjour.WireLawsTest

@[expose] public section

namespace HeaderProofs

private def bin (bs : List UInt8) : Lynx.Term :=
  .bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)

private def u32BeBytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat ((n / 16777216) % 256),
   UInt8.ofNat ((n / 65536) % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat (n % 256)]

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
    rw [← Nat.pow_add]
    have : 8 - k + k = 8 := by omega
    rw [this]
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
  · rw [Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.toBits_length_aligned]
    rfl
  · intro i h1 h2
    simp only [Lynx.Term.Bitstring.integerBits_length] at h1
    simp only [Lynx.Term.Bitstring.integerBits, Lynx.Term.Bitstring.toBits,
      List.getElem_map, List.getElem_range, Bool.false_eq_true, ↓reduceIte]
    have hidx : i / 8 < (ByteArray.mk (u32BeBytes n).toArray).size := by
      change i / 8 < 4; omega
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
      simp only [hq, ByteArray.getElem_eq_getElem_data, u32BeBytes, List.getElem_toArray,
        List.getElem_cons_zero]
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

private theorem matchTail_aligned (bs : List UInt8) :
    Lynx.Term.Bitstring.matchTail (bin bs) (.atom "all") 8 = Bool.true := by
  simp only [bin, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize]
  by_cases h : (ByteArray.mk bs.toArray).size = 0 <;> simp [h]

private theorem matchEnd_empty :
    Lynx.Term.Bitstring.matchEnd (bin []) = Bool.true := by
  decide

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

private theorem binarySegment_all_bin (bs : List UInt8) :
    Lynx.Term.Bitstring.binarySegment (bin bs) (.atom "all") 8 = .ok (bin bs) :=
  Lynx.Term.Bitstring.binarySegment_aligned ⟨bs.toArray⟩

private theorem append_bin (a b : List UInt8) :
    Lynx.Term.Bitstring.append (bin a) (bin b) = .ok (bin (a ++ b)) := by
  simp [bin, Lynx.Term.Bitstring.append_bytes]

private theorem is_binary_bin (bs : List UInt8) :
    Erlang.erlang.«is_binary/1» (bin bs) = .ok Lynx.Term.true := rfl

private theorem byte_size_bin (bs : List UInt8) :
    Erlang.erlang.«byte_size/1» (bin bs) = .ok (.integer bs.length) := by
  simp [bin, Erlang.erlang.«byte_size/1», ByteArray.size]

private theorem encode_header_bytes (vn dn fn opn rn : Nat) (ctx : List UInt8)
    (hv : vn < 2 ^ 32) (hd : dn < 2 ^ 32) (hf : fn < 2 ^ 32) (ho : opn < 2 ^ 32)
    (hr : rn < 2 ^ 32) (hctx : ctx.length = 8) :
    let full : List UInt8 :=
      u32BeBytes vn ++ u32BeBytes dn ++ u32BeBytes fn ++ u32BeBytes opn ++ ctx ++ u32BeBytes rn
    Elixir.Zeroconf.Bonjour.Wire.Header.«encode/1»
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
        (.atom "version", .integer vn),
        (.atom "datalen", .integer dn),
        (.atom "ipc_flags", .integer fn),
        (.atom "op", .integer opn),
        (.atom "client_context", bin ctx),
        (.atom "reg_index", .integer rn)]) =
      .ok (.tuple #[.atom "ok", bin full]) := by
  intro full
  have hctx_seg := binarySegment_exact8 ctx hctx
  have hvmax : (vn : Int) ≤ 4294967295 := by omega
  have hdmax : (dn : Int) ≤ 4294967295 := by omega
  have hfmax : (fn : Int) ≤ 4294967295 := by omega
  have homax : (opn : Int) ≤ 4294967295 := by omega
  have hrmax : (rn : Int) ≤ 4294967295 := by omega
  simp [Elixir.Zeroconf.Bonjour.Wire.Header.«encode/1»,
    Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin, byte_size_bin,
    hvmax, hdmax, hfmax, homax, hrmax, hctx,
    integerSegment_u32_big, hctx_seg, Except.bind, append_bin, full, List.append_assoc]

theorem header_roundtrip (version datalen ipc_flags op client_context reg_index : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«header_roundtrip:requires/6»
        version datalen ipc_flags op client_context reg_index = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«header_roundtrip:ensures/6»
        version datalen ipc_flags op client_context reg_index = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«header_roundtrip:requires/6»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hv0⟩, hvmax⟩, hd⟩, hd0⟩, hdmax⟩, hf⟩, hf0⟩, hfmax⟩,
    ho⟩, ho0⟩, homax⟩, hcb⟩, hcsz⟩, hr⟩, hr0⟩, hrmax⟩
  cases version <;> simp [Erlang.erlang.«is_integer/1»] at hv
  cases datalen <;> simp [Erlang.erlang.«is_integer/1»] at hd
  cases ipc_flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases op <;> simp [Erlang.erlang.«is_integer/1»] at ho
  cases client_context <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases reg_index <;> simp [Erlang.erlang.«is_integer/1»] at hr
  rename_i v d f o bytes trailing valid r
  have htr0 : trailing = 0 := by
    rcases trailing with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at hcb
  subst htr0
  simp at hv0 hvmax hd0 hdmax hf0 hfmax ho0 homax hr0 hrmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz
  obtain ⟨vn, rfl⟩ := Int.eq_ofNat_of_zero_le hv0
  obtain ⟨dn, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨opn, rfl⟩ := Int.eq_ofNat_of_zero_le ho0
  obtain ⟨rn, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
  rcases bytes with ⟨⟨ctx⟩⟩
  have hctx_len : ctx.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hv_lt : vn < 2 ^ 32 := by omega
  have hd_lt : dn < 2 ^ 32 := by omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have ho_lt : opn < 2 ^ 32 := by omega
  have hr_lt : rn < 2 ^ 32 := by omega
  let t4 : List UInt8 := u32BeBytes rn
  let t3 : List UInt8 := ctx ++ t4
  let t2 : List UInt8 := u32BeBytes opn ++ t3
  let t1 : List UInt8 := u32BeBytes fn ++ t2
  let t0 : List UInt8 := u32BeBytes dn ++ t1
  let full : List UInt8 := u32BeBytes vn ++ t0
  have hfull_eq : u32BeBytes vn ++ u32BeBytes dn ++ u32BeBytes fn ++ u32BeBytes opn ++ ctx ++ u32BeBytes rn = full := by
    simp [full, t0, t1, t2, t3, t4, List.append_assoc]
  have henc := encode_header_bytes vn dn fn opn rn ctx hv_lt hd_lt hf_lt ho_lt hr_lt hctx_len
  rw [hfull_eq] at henc
  have hfull_len : full.length = 28 := by
    simp [full, t0, t1, t2, t3, t4, u32BeBytes, hctx_len]
  have hmi0 : Lynx.Term.Bitstring.matchInteger (bin full) (.integer 32) 1 Bool.false Bool.false =
      some (.integer vn, bin t0) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes vn) t0 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl vn hv_lt] at h; exact h
  have hmi1 : Lynx.Term.Bitstring.matchInteger (bin t0) (.integer 32) 1 Bool.false Bool.false =
      some (.integer dn, bin t1) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes dn) t1 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl dn hd_lt] at h; exact h
  have hmi2 : Lynx.Term.Bitstring.matchInteger (bin t1) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin t2) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes fn) t2 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl fn hf_lt] at h; exact h
  have hmi3 : Lynx.Term.Bitstring.matchInteger (bin t2) (.integer 32) 1 Bool.false Bool.false =
      some (.integer opn, bin t3) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes opn) t3 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl opn ho_lt] at h; exact h
  have hmb : Lynx.Term.Bitstring.matchBinary (bin t3) (.integer 8) 8 = some (bin ctx, bin t4) := by
    have h := matchBinary_prefix t3 8 (by simp [t3, hctx_len])
    have ht : t3.take 8 = ctx := by
      rw [show t3 = ctx ++ t4 from rfl, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hd' : t3.drop 8 = t4 := by
      rw [show t3 = ctx ++ t4 from rfl, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [ht, hd'] at h; exact h
  have hmi4 : Lynx.Term.Bitstring.matchInteger (bin t4) (.integer 32) 1 Bool.false Bool.false =
      some (.integer rn, bin []) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes rn) [] (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl rn hr_lt, List.append_nil] at h; exact h
  have hdec : Elixir.Zeroconf.Bonjour.Wire.Header.«decode/1» (bin full) =
      .ok (.tuple #[.atom "ok",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "version", .integer vn),
          (.atom "datalen", .integer dn),
          (.atom "ipc_flags", .integer fn),
          (.atom "op", .integer opn),
          (.atom "client_context", bin ctx),
          (.atom "reg_index", .integer rn)]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Header.«decode/1»,
      is_binary_bin, byte_size_bin, hfull_len,
      hmi0, hmi1, hmi2, hmi3, hmb, hmi4, matchEnd_empty, Lynx.Term.Bitstring.extract]
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«header_roundtrip:ensures/6»
      (.integer vn) (.integer dn) (.integer fn) (.integer opn) (bin ctx) (.integer rn) = .ok Lynx.Term.true
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«header_roundtrip:ensures/6»,
    henc, hdec, byte_size_bin, hfull_len]

theorem header_take_preserves_trailing (version datalen ipc_flags op client_context reg_index trailing : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«header_take_preserves_trailing:requires/7»
        version datalen ipc_flags op client_context reg_index trailing = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«header_take_preserves_trailing:ensures/7»
        version datalen ipc_flags op client_context reg_index trailing = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«header_take_preserves_trailing:requires/7»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hv0⟩, hvmax⟩, hd⟩, hd0⟩, hdmax⟩, hf⟩, hf0⟩, hfmax⟩,
    ho⟩, ho0⟩, homax⟩, hcb⟩, hcsz⟩, hr⟩, hr0⟩, hrmax⟩, htb⟩
  cases version <;> simp [Erlang.erlang.«is_integer/1»] at hv
  cases datalen <;> simp [Erlang.erlang.«is_integer/1»] at hd
  cases ipc_flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases op <;> simp [Erlang.erlang.«is_integer/1»] at ho
  cases client_context <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases reg_index <;> simp [Erlang.erlang.«is_integer/1»] at hr
  cases trailing <;> simp [Erlang.erlang.«is_binary/1»] at htb
  rename_i v d f o bytes tr1 v1 r tbytes tr2 v2
  have htr1 : tr1 = 0 := by rcases tr1 with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have htr2 : tr2 = 0 := by rcases tr2 with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at htb
  subst htr1; subst htr2
  simp at hv0 hvmax hd0 hdmax hf0 hfmax ho0 homax hr0 hrmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz
  obtain ⟨vn, rfl⟩ := Int.eq_ofNat_of_zero_le hv0
  obtain ⟨dn, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨opn, rfl⟩ := Int.eq_ofNat_of_zero_le ho0
  obtain ⟨rn, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
  rcases bytes with ⟨⟨ctx⟩⟩
  rcases tbytes with ⟨⟨tb⟩⟩
  have hctx_len : ctx.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hv_lt : vn < 2 ^ 32 := by omega
  have hd_lt : dn < 2 ^ 32 := by omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have ho_lt : opn < 2 ^ 32 := by omega
  have hr_lt : rn < 2 ^ 32 := by omega
  let full : List UInt8 :=
    u32BeBytes vn ++ u32BeBytes dn ++ u32BeBytes fn ++ u32BeBytes opn ++ ctx ++ u32BeBytes rn
  have henc := encode_header_bytes vn dn fn opn rn ctx hv_lt hd_lt hf_lt ho_lt hr_lt hctx_len
  let s4 : List UInt8 := u32BeBytes rn ++ tb
  let s3 : List UInt8 := ctx ++ s4
  let s2 : List UInt8 := u32BeBytes opn ++ s3
  let s1 : List UInt8 := u32BeBytes fn ++ s2
  let s0 : List UInt8 := u32BeBytes dn ++ s1
  let joined : List UInt8 := u32BeBytes vn ++ s0
  have hjoin_eq : full ++ tb = joined := by
    simp [full, joined, s0, s1, s2, s3, s4, List.append_assoc]
  have hnot_lt28 : ¬ (joined.length : Int) < 28 := by
    simp [joined, s0, s1, s2, s3, s4, u32BeBytes, hctx_len]; omega
  have hmi0 : Lynx.Term.Bitstring.matchInteger (bin joined) (.integer 32) 1 Bool.false Bool.false =
      some (.integer vn, bin s0) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes vn) s0 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl vn hv_lt] at h; exact h
  have hmi1 : Lynx.Term.Bitstring.matchInteger (bin s0) (.integer 32) 1 Bool.false Bool.false =
      some (.integer dn, bin s1) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes dn) s1 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl dn hd_lt] at h; exact h
  have hmi2 : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin s2) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes fn) s2 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl fn hf_lt] at h; exact h
  have hmi3 : Lynx.Term.Bitstring.matchInteger (bin s2) (.integer 32) 1 Bool.false Bool.false =
      some (.integer opn, bin s3) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes opn) s3 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl opn ho_lt] at h; exact h
  have hmb : Lynx.Term.Bitstring.matchBinary (bin s3) (.integer 8) 8 = some (bin ctx, bin s4) := by
    have h := matchBinary_prefix s3 8 (by simp [s3, hctx_len])
    have ht : s3.take 8 = ctx := by
      rw [show s3 = ctx ++ s4 from rfl, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hd' : s3.drop 8 = s4 := by
      rw [show s3 = ctx ++ s4 from rfl, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [ht, hd'] at h; exact h
  have hmi4 : Lynx.Term.Bitstring.matchInteger (bin s4) (.integer 32) 1 Bool.false Bool.false =
      some (.integer rn, bin tb) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes rn) tb (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
    rw [u32BeBytes_foldl rn hr_lt] at h; exact h
  have hmt : Lynx.Term.Bitstring.matchTail (bin tb) (.atom "all") 8 = Bool.true := matchTail_aligned tb
  have htake : Elixir.Zeroconf.Bonjour.Wire.Header.«take/1» (bin joined) =
      .ok (.tuple #[.atom "ok",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "version", .integer vn),
          (.atom "datalen", .integer dn),
          (.atom "ipc_flags", .integer fn),
          (.atom "op", .integer opn),
          (.atom "client_context", bin ctx),
          (.atom "reg_index", .integer rn)],
        bin tb]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Header.«take/1»,
      is_binary_bin, byte_size_bin, hnot_lt28,
      hmi0, hmi1, hmi2, hmi3, hmb, hmi4, hmt, Lynx.Term.Bitstring.extract]
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«header_take_preserves_trailing:ensures/7»
      (.integer vn) (.integer dn) (.integer fn) (.integer opn) (bin ctx) (.integer rn) (bin tb) = .ok Lynx.Term.true
  have henc' :
      Elixir.Zeroconf.Bonjour.Wire.Header.«encode/1»
        (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "version", .integer vn),
          (.atom "datalen", .integer dn),
          (.atom "ipc_flags", .integer fn),
          (.atom "op", .integer opn),
          (.atom "client_context", bin ctx),
          (.atom "reg_index", .integer rn)]) =
        .ok (.tuple #[.atom "ok", bin full]) := henc
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«header_take_preserves_trailing:ensures/7»,
    henc', binarySegment_all_bin, append_bin, hjoin_eq, Except.bind, htake]

theorem header_decode_total (input : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«header_decode_total:requires/1» input = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«header_decode_total:ensures/1» input = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«header_decode_total:requires/1»] at requires
  cases input <;> simp [Erlang.erlang.«is_binary/1»] at requires
  rename_i bytes trailing valid
  have htr : trailing = 0 := by rcases trailing with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at requires
  subst htr
  rcases bytes with ⟨⟨bs⟩⟩
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«header_decode_total:ensures/1» (bin bs) = .ok Lynx.Term.true
  by_cases h28 : bs.length = 28
  · let b0 := bs.take 4; let r0 := bs.drop 4
    let b1 := r0.take 4; let r1 := r0.drop 4
    let b2 := r1.take 4; let r2 := r1.drop 4
    let b3 := r2.take 4; let r3 := r2.drop 4
    let ctx := r3.take 8; let b4 := r3.drop 8
    have eq0 : b0 ++ r0 = bs := List.take_append_drop 4 bs
    have eq1 : b1 ++ r1 = r0 := List.take_append_drop 4 r0
    have eq2 : b2 ++ r2 = r1 := List.take_append_drop 4 r1
    have eq3 : b3 ++ r3 = r2 := List.take_append_drop 4 r2
    let v0 : Nat := b0.foldl (fun v b => v * 256 + b.toNat) 0
    let v1 : Nat := b1.foldl (fun v b => v * 256 + b.toNat) 0
    let v2 : Nat := b2.foldl (fun v b => v * 256 + b.toNat) 0
    let v3 : Nat := b3.foldl (fun v b => v * 256 + b.toNat) 0
    let v4 : Nat := b4.foldl (fun v b => v * 256 + b.toNat) 0
    have hmi0 : Lynx.Term.Bitstring.matchInteger (bin bs) (.integer 32) 1 Bool.false Bool.false =
        some (.integer v0, bin r0) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes b0 r0 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b0, h28])
      simpa only [bin, eq0, v0] using h
    have hmi1 : Lynx.Term.Bitstring.matchInteger (bin r0) (.integer 32) 1 Bool.false Bool.false =
        some (.integer v1, bin r1) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes b1 r1 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b1, r0, h28])
      simpa only [bin, eq1, v1] using h
    have hmi2 : Lynx.Term.Bitstring.matchInteger (bin r1) (.integer 32) 1 Bool.false Bool.false =
        some (.integer v2, bin r2) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes b2 r2 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b2, r1, r0, h28])
      simpa only [bin, eq2, v2] using h
    have hmi3 : Lynx.Term.Bitstring.matchInteger (bin r2) (.integer 32) 1 Bool.false Bool.false =
        some (.integer v3, bin r3) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes b3 r3 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b3, r2, r1, r0, h28])
      simpa only [bin, eq3, v3] using h
    have hmb : Lynx.Term.Bitstring.matchBinary (bin r3) (.integer 8) 8 = some (bin ctx, bin b4) :=
      matchBinary_prefix r3 8 (by simp [r3, r2, r1, r0, h28])
    have hmi4 : Lynx.Term.Bitstring.matchInteger (bin b4) (.integer 32) 1 Bool.false Bool.false =
        some (.integer v4, bin []) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes b4 [] (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [b4, r3, r2, r1, r0, h28])
      simpa only [bin, List.append_nil, v4] using h
    have hctx_len : ctx.length = 8 := by simp [ctx, r3, r2, r1, r0, h28]
    have hdec : Elixir.Zeroconf.Bonjour.Wire.Header.«decode/1» (bin bs) =
        .ok (.tuple #[.atom "ok",
          .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
            (.atom "version", .integer v0),
            (.atom "datalen", .integer v1),
            (.atom "ipc_flags", .integer v2),
            (.atom "op", .integer v3),
            (.atom "client_context", bin ctx),
            (.atom "reg_index", .integer v4)]]) := by
      simp [Elixir.Zeroconf.Bonjour.Wire.Header.«decode/1»,
        is_binary_bin, byte_size_bin, h28,
        hmi0, hmi1, hmi2, hmi3, hmb, hmi4, matchEnd_empty, Lynx.Term.Bitstring.extract]
    simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«header_decode_total:ensures/1»,
      hdec, Lynx.Term.getMapKeys, byte_size_bin, h28, hctx_len]
  · have hne28 : (bs.length : Int) ≠ 28 := by omega
    have hdec : Elixir.Zeroconf.Bonjour.Wire.Header.«decode/1» (bin bs) =
        .ok (.tuple #[.atom "error", .atom "invalid_header_size"]) := by
      simp [Elixir.Zeroconf.Bonjour.Wire.Header.«decode/1», is_binary_bin, byte_size_bin, hne28]
    simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«header_decode_total:ensures/1»,
      hdec, byte_size_bin, hne28]

end HeaderProofs
