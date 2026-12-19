def escape_github(text: str, prop: bool = False) -> str:
    """Escape a GitHub workflow command's message, or a property value when `prop`."""
    text = text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    return text.replace(":", "%3A").replace(",", "%2C") if prop else text
