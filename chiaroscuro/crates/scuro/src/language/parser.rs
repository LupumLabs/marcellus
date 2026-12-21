use super::{InvalidLanguageTag, LanguageTag};

pub(super) fn canonicalize_language_tag(value: &str) -> Result<Box<str>, InvalidLanguageTag> {
    if value.len() > LanguageTag::MAX_LEXICAL_BYTES {
        return Err(InvalidLanguageTag::LexicalTooLong {
            length: value.len(),
            maximum: LanguageTag::MAX_LEXICAL_BYTES,
        });
    }

    let normalized = normalize_xs_language(value);
    if normalized.is_empty() {
        return Err(InvalidLanguageTag::Empty);
    }
    if normalized.len() > LanguageTag::MAX_BYTES {
        return Err(InvalidLanguageTag::CanonicalTooLong {
            length: normalized.len(),
            maximum: LanguageTag::MAX_BYTES,
        });
    }
    validate_bcp47(&normalized)?;

    Ok(normalized.into_boxed_str())
}

fn validate_bcp47(value: &str) -> Result<(), InvalidLanguageTag> {
    if is_grandfathered(value) {
        return Ok(());
    }

    let subtags = value.split('-').collect::<Vec<_>>();
    if subtags.iter().any(|subtag| subtag.is_empty()) {
        return Err(InvalidLanguageTag::NotWellFormed);
    }
    if subtags.first() == Some(&"x") {
        return validate_private_use(&subtags[1..]);
    }

    let Some(language) = subtags.first() else {
        return Err(InvalidLanguageTag::NotWellFormed);
    };
    if !is_alpha(language) || !(2..=8).contains(&language.len()) {
        return Err(InvalidLanguageTag::NotWellFormed);
    }

    let mut index = 1;
    if language.len() <= 3 {
        let mut extlang_count = 0;
        while extlang_count < 3
            && subtags
                .get(index)
                .is_some_and(|subtag| subtag.len() == 3 && is_alpha(subtag))
        {
            index += 1;
            extlang_count += 1;
        }
    }
    if subtags
        .get(index)
        .is_some_and(|subtag| subtag.len() == 4 && is_alpha(subtag))
    {
        index += 1;
    }
    if subtags.get(index).is_some_and(|subtag| {
        (subtag.len() == 2 && is_alpha(subtag))
            || (subtag.len() == 3 && subtag.bytes().all(|byte| byte.is_ascii_digit()))
    }) {
        index += 1;
    }

    let mut variants = Vec::new();
    while subtags.get(index).is_some_and(|subtag| is_variant(subtag)) {
        let variant = subtags[index];
        if variants.contains(&variant) {
            return Err(InvalidLanguageTag::DuplicateVariant);
        }
        variants.push(variant);
        index += 1;
    }

    let mut extension_singletons = [false; 36];
    while subtags
        .get(index)
        .is_some_and(|subtag| is_extension_singleton(subtag))
    {
        let singleton = subtags[index].as_bytes()[0];
        let singleton_index = alphanumeric_index(singleton);
        if extension_singletons[singleton_index] {
            return Err(InvalidLanguageTag::DuplicateExtension);
        }
        extension_singletons[singleton_index] = true;
        index += 1;

        let extension_start = index;
        while subtags
            .get(index)
            .is_some_and(|subtag| (2..=8).contains(&subtag.len()) && is_alphanumeric(subtag))
        {
            index += 1;
        }
        if index == extension_start {
            return Err(InvalidLanguageTag::NotWellFormed);
        }
    }

    if subtags.get(index) == Some(&"x") {
        validate_private_use(&subtags[index + 1..])?;
        index = subtags.len();
    }

    if index == subtags.len() {
        Ok(())
    } else {
        Err(InvalidLanguageTag::NotWellFormed)
    }
}

fn validate_private_use(subtags: &[&str]) -> Result<(), InvalidLanguageTag> {
    if subtags.is_empty()
        || subtags
            .iter()
            .any(|subtag| !(1..=8).contains(&subtag.len()) || !is_alphanumeric(subtag))
    {
        Err(InvalidLanguageTag::NotWellFormed)
    } else {
        Ok(())
    }
}

fn is_variant(subtag: &str) -> bool {
    ((5..=8).contains(&subtag.len()) && is_alphanumeric(subtag))
        || (subtag.len() == 4 && subtag.as_bytes()[0].is_ascii_digit() && is_alphanumeric(subtag))
}

fn is_extension_singleton(subtag: &str) -> bool {
    subtag.len() == 1 && subtag != "x" && is_alphanumeric(subtag)
}

fn alphanumeric_index(byte: u8) -> usize {
    if byte.is_ascii_digit() {
        usize::from(byte - b'0')
    } else {
        usize::from(byte - b'a') + 10
    }
}

fn is_alpha(subtag: &str) -> bool {
    subtag.bytes().all(|byte| byte.is_ascii_alphabetic())
}

fn is_alphanumeric(subtag: &str) -> bool {
    subtag.bytes().all(|byte| byte.is_ascii_alphanumeric())
}

fn is_grandfathered(value: &str) -> bool {
    matches!(
        value,
        "art-lojban"
            | "cel-gaulish"
            | "en-gb-oed"
            | "i-ami"
            | "i-bnn"
            | "i-default"
            | "i-enochian"
            | "i-hak"
            | "i-klingon"
            | "i-lux"
            | "i-mingo"
            | "i-navajo"
            | "i-pwn"
            | "i-tao"
            | "i-tay"
            | "i-tsu"
            | "no-bok"
            | "no-nyn"
            | "sgn-be-fr"
            | "sgn-be-nl"
            | "sgn-ch-de"
            | "zh-guoyu"
            | "zh-hakka"
            | "zh-min"
            | "zh-min-nan"
            | "zh-xiang"
    )
}

fn normalize_xs_language(value: &str) -> String {
    let mut normalized = String::with_capacity(value.len().min(LanguageTag::MAX_BYTES));
    let mut separator_pending = false;

    for character in value.chars() {
        if matches!(character, ' ' | '\t' | '\n' | '\r') {
            separator_pending = !normalized.is_empty();
            continue;
        }
        if separator_pending {
            normalized.push(' ');
            separator_pending = false;
        }
        normalized.push(character.to_ascii_lowercase());
    }

    normalized
}
